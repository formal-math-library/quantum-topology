import Canon.Published2.GluingFlip

/-!
# Making bistellar flips

A flip can be made at every patch of a gluing of tetrahedra, it determines the new gluing up to
isomorphism, and it can be undone by a flip.

* `Published2.GluingFlip.exchange`: the correspondence of the vertices of two facets.
* `Published2.GluingFlip.Patch.partner_eq`: the gluing inside a patch.
* `Published2.GluingFlip.IsFlip.symm`: the inverse flip.
* `Published2.GluingFlip.Patch.exists_isFlip`: a flip can be made at every patch.
* `Published2.GluingFlip.IsFlip.isIso`: the gluing after a flip is determined up to isomorphism.
-/

namespace Published2.GluingFlip

open Equiv

universe u v

section Exchange

variable {i j : Fin 5} (n : Fin 4 ≃ {v : Fin 5 // v ≠ i}) (m : Fin 4 ≃ {v : Fin 5 // v ≠ j})

/-- The vertices of the facet `i` correspond to those of the facet `j`: `i` and `j` are exchanged
and the others kept. -/
def slide (i j : Fin 5) : {v // v ≠ i} ≃ {v // v ≠ j} :=
  (swap i j).subtypeEquiv fun _ => not_congr ⟨fun h => h ▸ swap_apply_left i j,
    fun h => (swap i j).injective (h.trans (swap_apply_left i j).symm)⟩

/-- The correspondence on the labels of the vertices. -/
def exchange : Perm (Fin 4) :=
  n.trans ((slide i j).trans m.symm)

/-- The name of the image of a vertex. -/
theorem name_exchange (c : Fin 4) : (m (exchange n m c) : Fin 5) = swap i j (n c) := by
  simp [exchange, slide]

variable {n m}

/-- The map is the only one with these names. -/
theorem eq_exchange {φ : Perm (Fin 4)} (h : ∀ c, (m (φ c) : Fin 5) = swap i j (n c)) :
    φ = exchange n m :=
  Equiv.ext fun c => m.injective (Subtype.ext ((h c).trans (name_exchange n m c).symm))

variable (n m)

/-- The map back is the inverse. -/
theorem exchange_inv : (exchange n m)⁻¹ = exchange m n :=
  eq_exchange fun c => by
    obtain ⟨c, rfl⟩ := (exchange n m).surjective c
    rw [Perm.inv_def, symm_apply_apply, name_exchange, swap_comm, swap_apply_self]

end Exchange

/-- Tetrahedra that stand for facets of the 4-simplex, whether or not they are glued. -/
structure Facets (τ : Type u) (F : Finset (Fin 5)) where
  /-- The tetrahedron that stands for a facet. -/
  tetrahedron : F ↪ τ
  /-- The vertex of the 4-simplex for which a vertex of such a tetrahedron stands. -/
  name (i : F) : Fin 4 ≃ {v : Fin 5 // v ≠ i}

/-- The tetrahedra of a patch, without the gluing. -/
abbrev Patch.toFacets {τ : Type u} {g : TetrahedralGluing τ} {F : Finset (Fin 5)} (p : Patch g F) :
    Facets τ F :=
  ⟨p.tetrahedron, p.name⟩

variable {τ : Type u} {σ : Type v} {F G : Finset (Fin 5)} {p : Facets τ F} {q : Facets σ G}
  {e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron}}
  {π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)} {x : τ × Fin 4} {y y' : σ × Fin 4}
  {φ φ' : Perm (Fin 4)}

/-- A face between two tetrahedra of a patch. -/
def Facets.IsInner (p : Facets τ F) (x : τ × Fin 4) : Prop :=
  ∃ i j : F, p.tetrahedron i = x.1 ∧ (p.name i x.2 : Fin 5) = j

/-- The face `y` takes the place of the face `x`, as in `TakesPlace`, before the new tetrahedra are
glued to each other. -/
inductive Replaces (p : Facets τ F) (q : Facets σ G)
    (e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron})
    (π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)) :
    τ × Fin 4 → σ × Fin 4 → Perm (Fin 4) → Prop
  | outside (t : {t // t ∉ Set.range p.tetrahedron}) (a : Fin 4) :
      Replaces p q e π (t, a) (e t, π t a) (π t)
  | border (i : F) (j : G) (a : Fin 4) (φ : Perm (Fin 4)) (ha : (p.name i a : Fin 5) = j)
      (hφ : ∀ c, (q.name j (φ c) : Fin 5) = swap (i : Fin 5) j (p.name i c)) :
      Replaces p q e π (p.tetrahedron i, a) (q.tetrahedron j, φ a) φ

/-- The place of a face, in a form without indices. -/
theorem replaces_iff : Replaces p q e π x y φ ↔
    (∃ t, t.1 = x.1 ∧ y = ((e t : σ), π t x.2) ∧ φ = π t) ∨
      ∃ (i : F) (j : G), p.tetrahedron i = x.1 ∧ (p.name i x.2 : Fin 5) = j ∧
        y = (q.tetrahedron j, φ x.2) ∧ φ = exchange (p.name i) (q.name j) := by
  constructor
  · rintro (⟨t, a⟩ | ⟨i, j, a, φ, ha, hφ⟩)
    · exact .inl ⟨t, rfl, rfl, rfl⟩
    · exact .inr ⟨i, j, rfl, ha, rfl, eq_exchange hφ⟩
  · obtain ⟨t, a⟩ := x
    rintro (⟨t, rfl, rfl, rfl⟩ | ⟨i, j, rfl, ha, rfl, rfl⟩)
    · exact .outside t a
    · exact .border i j a _ ha (name_exchange _ _)

/-- The map of the vertices carries the vertex opposite to the face to the one opposite to the new
face. -/
theorem Replaces.apex_eq (h : Replaces p q e π x y φ) : φ x.2 = y.2 := by
  cases h <;> rfl

/-- Every face that does not lie between two old tetrahedra has a place. -/
theorem exists_replaces (hFG : IsCompl F G) (hx : ¬ p.IsInner x) :
    ∃ y φ, Replaces p q e π x y φ := by
  obtain ⟨t, a⟩ := x
  by_cases ht : t ∈ Set.range p.tetrahedron
  · obtain ⟨i, rfl⟩ := ht
    have hj : (p.name i a : Fin 5) ∈ G := by
      have h : (p.name i a : Fin 5) ∉ F := fun h => hx ⟨i, ⟨_, h⟩, rfl, rfl⟩
      rwa [← hFG.compl_eq, Finset.mem_compl]
    exact ⟨_, _, .border i ⟨_, hj⟩ a _ rfl (name_exchange _ (q.name ⟨_, hj⟩))⟩
  · exact ⟨_, _, .outside ⟨t, ht⟩ a⟩

/-- A face between two old tetrahedra has no place. -/
theorem Replaces.not_isInner (hFG : IsCompl F G) (h : Replaces p q e π x y φ) :
    ¬ p.IsInner x := by
  rintro ⟨i, j, hi, hj⟩
  rcases replaces_iff.1 h with ⟨t, ht, -, -⟩ | ⟨i', j', hi', hj', -, -⟩
  · exact t.2 ⟨i, hi.trans ht.symm⟩
  · obtain rfl := p.tetrahedron.injective (hi.trans hi'.symm)
    exact Finset.disjoint_left.1 hFG.disjoint j.2 (hj.symm.trans hj' ▸ j'.2)

/-- A face has only one place. -/
theorem Replaces.unique (h : Replaces p q e π x y φ) (h' : Replaces p q e π x y' φ') :
    y = y' ∧ φ = φ' := by
  rcases replaces_iff.1 h with ⟨t, ht, rfl, rfl⟩ | ⟨i, j, hi, hj, rfl, rfl⟩ <;>
    rcases replaces_iff.1 h' with ⟨t', ht', rfl, rfl⟩ | ⟨i', j', hi', hj', rfl, rfl⟩
  · obtain rfl : t = t' := Subtype.ext (ht.trans ht'.symm)
    exact ⟨rfl, rfl⟩
  · exact absurd ⟨i', hi'.trans ht.symm⟩ t.2
  · exact absurd ⟨i, hi.trans ht'.symm⟩ t'.2
  · obtain rfl := p.tetrahedron.injective (hi.trans hi'.symm)
    obtain rfl : j = j' := Subtype.ext (hj.symm.trans hj')
    exact ⟨rfl, rfl⟩

/-- The places seen from the other side. -/
theorem Replaces.symm (h : Replaces p q e π x y φ) :
    Replaces q p e.symm (fun s => (π (e.symm s))⁻¹) y x φ⁻¹ := by
  rcases replaces_iff.1 h with ⟨t, ht, rfl, rfl⟩ | ⟨i, j, hi, hj, rfl, rfl⟩
  · exact replaces_iff.2 (.inl ⟨e t, rfl, by simp [ht], by simp⟩)
  · refine replaces_iff.2 (.inr ⟨j, i, rfl, ?_, ?_, exchange_inv _ _⟩)
    · rw [name_exchange, hj, swap_apply_right]
    · simp [hi]

/-- The places seen from the other side. -/
theorem Replaces.comm : Replaces p q e π x y φ ↔
    Replaces q p e.symm (fun s => (π (e.symm s))⁻¹) y x φ⁻¹ :=
  ⟨Replaces.symm, fun h => by simpa using Replaces.symm h⟩

/-! ### Flips -/

section Patch

variable {g : TetrahedralGluing τ} {L : TetrahedralGluing σ} {p : Patch g F} {q : Patch L G}

/-- The two forms of the relation agree. -/
theorem takesPlace_iff {e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron}}
    {π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)} :
    TakesPlace p q e π x y φ ↔ Replaces p.toFacets q.toFacets e π x y φ := by
  obtain ⟨t, a⟩ := x
  obtain ⟨s, b⟩ := y
  constructor
  · rintro ⟨rfl, ⟨h, rfl, rfl⟩ | ⟨i, j, rfl, rfl, hj, h⟩⟩
    · exact .outside (p := p.toFacets) (q := q.toFacets) ⟨t, h⟩ a
    · exact .border (p := p.toFacets) (q := q.toFacets) i j a φ hj h
  · rintro (⟨t, a⟩ | ⟨i, j, a, φ, ha, hφ⟩)
    · exact ⟨rfl, .inl ⟨t.2, rfl, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨i, j, rfl, rfl, ha, hφ⟩⟩

/-- A flip in terms of the other form. -/
theorem isFlip_iff : IsFlip p q ↔ F.Nonempty ∧ G.Nonempty ∧ IsCompl F G ∧ ∃ e π, ∀ x y φ y' φ',
    Replaces p.toFacets q.toFacets e π x y φ →
      Replaces p.toFacets q.toFacets e π (g.partner x) y' φ' →
        L.partner y = y' ∧ L.vertexMap y = φ' * g.vertexMap x * φ⁻¹ := by
  simp only [← takesPlace_iff]
  rfl

/-- Two tetrahedra of a patch are glued along their common face. -/
theorem Patch.partner_eq {i j : F} {a : Fin 4} (ha : (p.name i a : Fin 5) = j) :
    g.partner (p.tetrahedron i, a) = (p.tetrahedron j, exchange (p.name i) (p.name j) a) ∧
      g.vertexMap (p.tetrahedron i, a) = exchange (p.name i) (p.name j) := by
  have h := eq_exchange (p.glued i j a ha).2
  exact ⟨Prod.ext (p.glued i j a ha).1 (by rw [← g.vertexMap_self, h]), h⟩

/-- The face glued to a face between two tetrahedra of a patch lies between them as well. -/
theorem Patch.isInner_partner (h : p.toFacets.IsInner x) : p.toFacets.IsInner (g.partner x) := by
  obtain ⟨t, a⟩ := x
  obtain ⟨i, j, rfl, hj⟩ := h
  rw [(Patch.partner_eq hj).1]
  exact ⟨j, i, rfl, by rw [name_exchange, hj, swap_apply_right]⟩

/-- A face has a place exactly when its partner has one. -/
theorem Patch.isInner_partner_iff : p.toFacets.IsInner (g.partner x) ↔ p.toFacets.IsInner x :=
  ⟨fun h => by simpa only [g.partner_partner] using Patch.isInner_partner h, Patch.isInner_partner⟩

/-- A flip can be undone by a flip. -/
theorem IsFlip.symm (h : IsFlip p q) : IsFlip q p := by
  obtain ⟨hF, hG, hFG, e, π, h⟩ := isFlip_iff.1 h
  refine isFlip_iff.2 ⟨hG, hF, hFG.symm, e.symm, fun s => (π (e.symm s))⁻¹,
    fun y x φ x' φ' h1 h2 => ?_⟩
  have h1' : Replaces p.toFacets q.toFacets e π x y φ⁻¹ := Replaces.comm.2 (by simpa using h1)
  have h2' : Replaces p.toFacets q.toFacets e π x' (L.partner y) φ'⁻¹ :=
    Replaces.comm.2 (by simpa using h2)
  obtain ⟨y', ψ, h3⟩ := exists_replaces (q := q.toFacets) (e := e) (π := π) hFG
    (mt Patch.isInner_partner_iff.1 (Replaces.not_isInner hFG h1'))
  obtain ⟨h4, h5⟩ := h _ _ _ _ _ h1' h3
  obtain ⟨h6, h7⟩ := Replaces.unique (Replaces.comm.1 h2') (Replaces.comm.1 (h4 ▸ h3))
  rw [inv_inv] at h7
  exact ⟨h6.symm, by rw [h5, h7]; group⟩

end Patch

/-! ### The gluing after a flip -/

/-- A relation that glues every face to exactly one other face is given by a gluing. -/
private theorem exists_of_relation {R : σ × Fin 4 → σ × Fin 4 → Perm (Fin 4) → Prop}
    (total : ∀ y, ∃ y' φ, R y y' φ)
    (unique : ∀ {y y₁ y₂ φ₁ φ₂}, R y y₁ φ₁ → R y y₂ φ₂ → y₁ = y₂ ∧ φ₁ = φ₂)
    (symm : ∀ {y y' φ}, R y y' φ → R y' y φ⁻¹) (ne : ∀ {y φ}, ¬ R y y φ)
    (apex : ∀ {y y' φ}, R y y' φ → φ y.2 = y'.2) :
    ∃ L : TetrahedralGluing σ, ∀ {y y' φ}, R y y' φ → L.partner y = y' ∧ L.vertexMap y = φ := by
  choose f φ h using total
  exact ⟨{
    partner := f
    vertexMap := φ
    partner_partner := fun y => (unique (h _) (symm (h y))).1
    partner_ne := fun y hy => ne (φ := φ y) (by simpa only [hy] using h y)
    vertexMap_self := fun y => apex (h y)
    vertexMap_partner := fun y => (unique (h _) (symm (h y))).2 }, fun hy => unique (h _) hy⟩

section Exists

variable {g : TetrahedralGluing τ}

/-- The gluing after a flip: the new tetrahedra are glued to each other along their common faces,
and the other faces are glued like those whose places they take. -/
inductive GlueTo (p : Patch g F) (q : Facets σ G)
    (e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron})
    (π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)) :
    σ × Fin 4 → σ × Fin 4 → Perm (Fin 4) → Prop
  | inner (i j : G) (a : Fin 4) (ha : (q.name i a : Fin 5) = j) :
      GlueTo p q e π (q.tetrahedron i, a) (q.tetrahedron j, exchange (q.name i) (q.name j) a)
        (exchange (q.name i) (q.name j))
  | outer {x : τ × Fin 4} {y y' : σ × Fin 4} {φ φ' : Perm (Fin 4)}
      (h : Replaces p.toFacets q e π x y φ)
      (h' : Replaces p.toFacets q e π (g.partner x) y' φ') :
      GlueTo p q e π y y' (φ' * g.vertexMap x * φ⁻¹)

/-- The tetrahedra of a patch can be replaced by tetrahedra for the other facets.  The new
tetrahedra, their labels, and the labels of the kept tetrahedra can be chosen. -/
theorem Patch.exists_gluing (p : Patch g F) (hFG : IsCompl F G) (q : Facets σ G)
    (e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron})
    (π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)) :
    ∃ (L : TetrahedralGluing σ) (q' : Patch L G), q'.toFacets = q ∧
      ∀ x y φ y' φ', Replaces p.toFacets q e π x y φ →
        Replaces p.toFacets q e π (g.partner x) y' φ' →
          L.partner y = y' ∧ L.vertexMap y = φ' * g.vertexMap x * φ⁻¹ := by
  have hout {x y φ} (h : Replaces p.toFacets q e π x y φ) : ¬ q.IsInner y :=
    Replaces.not_isInner hFG.symm (Replaces.comm.1 h)
  have hin (i j : G) (a : Fin 4) (ha : (q.name i a : Fin 5) = j) :
      q.IsInner (q.tetrahedron i, a) := ⟨i, j, rfl, ha⟩
  have total (y) : ∃ y' φ, GlueTo p q e π y y' φ := by
    by_cases hy : q.IsInner y
    · obtain ⟨t, a⟩ := y
      obtain ⟨i, j, rfl, hj⟩ := hy
      exact ⟨_, _, .inner i j a hj⟩
    · obtain ⟨x, φ, h⟩ := exists_replaces (q := p.toFacets) (e := e.symm)
        (π := fun s => (π (e.symm s))⁻¹) hFG.symm hy
      have h := Replaces.comm.2 ((inv_inv φ).symm ▸ h)
      obtain ⟨y', φ', h'⟩ := exists_replaces (q := q) (e := e) (π := π) hFG
        (mt Patch.isInner_partner_iff.1 (Replaces.not_isInner hFG h))
      exact ⟨_, _, .outer h h'⟩
  have unique {y y₁ y₂ φ₁ φ₂} (h₁ : GlueTo p q e π y y₁ φ₁) (h₂ : GlueTo p q e π y y₂ φ₂) :
      y₁ = y₂ ∧ φ₁ = φ₂ := by
    cases h₁ with
    | inner i j a ha =>
      generalize hy : (q.tetrahedron i, a) = y at h₂
      cases h₂ with
      | inner i' j' a' ha' =>
        obtain ⟨hi, rfl⟩ := Prod.ext_iff.1 hy
        obtain rfl := q.tetrahedron.injective hi
        obtain rfl : j = j' := Subtype.ext (ha.symm.trans ha')
        exact ⟨rfl, rfl⟩
      | outer h _ => exact absurd (hy ▸ hin i j a ha) (hout h)
    | outer h h' =>
      cases h₂ with
      | inner i j a ha => exact absurd (hin i j a ha) (hout h)
      | outer k k' =>
        obtain ⟨rfl, h1⟩ := Replaces.unique (Replaces.comm.1 h) (Replaces.comm.1 k)
        obtain rfl := inv_injective h1
        obtain ⟨rfl, rfl⟩ := Replaces.unique h' k'
        exact ⟨rfl, rfl⟩
  have symm {y y' φ} (h : GlueTo p q e π y y' φ) : GlueTo p q e π y' y φ⁻¹ := by
    cases h with
    | inner i j a ha =>
      have h := GlueTo.inner (p := p) (e := e) (π := π) j i (exchange (q.name i) (q.name j) a)
        (by rw [name_exchange, ha, swap_apply_right])
      rw [← exchange_inv (q.name i)] at h
      simpa using h
    | outer h h' =>
      have := GlueTo.outer h' (by rwa [g.partner_partner])
      rwa [g.vertexMap_partner, show ∀ a b c : Perm (Fin 4), a * b⁻¹ * c⁻¹ = (c * b * a⁻¹)⁻¹ by
        intros; group] at this
  have ne {y y' φ} (h : GlueTo p q e π y y' φ) : y ≠ y' := by
    cases h with
    | inner i j a ha =>
      intro hy
      obtain rfl := q.tetrahedron.injective (Prod.ext_iff.1 hy).1
      exact (q.name i a).2 ha
    | outer h h' =>
      rintro rfl
      exact g.partner_ne _ (Replaces.unique (Replaces.comm.1 h) (Replaces.comm.1 h')).1.symm
  have apex {y y' φ} (h : GlueTo p q e π y y' φ) : φ y.2 = y'.2 := by
    cases h with
    | inner i j a ha => rfl
    | outer h h' =>
      rw [← Replaces.apex_eq h, ← Replaces.apex_eq h', ← g.vertexMap_self]
      simp
  obtain ⟨L, hL⟩ := exists_of_relation total unique symm (fun h => ne h rfl) apex
  refine ⟨L, ⟨q.tetrahedron, q.name, fun i j a ha => ?_⟩, rfl,
    fun x y φ y' φ' h h' => hL (.outer h h')⟩
  obtain ⟨h1, h2⟩ := hL (.inner i j a ha)
  exact ⟨congrArg Prod.fst h1, fun c => by rw [h2, name_exchange]⟩

/-- **A flip can be made at every patch.** -/
theorem Patch.exists_isFlip (p : Patch g F) (hF : F.Nonempty) (hG : G.Nonempty) (hFG : IsCompl F G)
    (q : Facets σ G)
    (e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron})
    (π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)) :
    ∃ (L : TetrahedralGluing σ) (q' : Patch L G), q'.toFacets = q ∧ IsFlip p q' ∧
      ∀ x y φ y' φ', Replaces p.toFacets q e π x y φ →
        Replaces p.toFacets q e π (g.partner x) y' φ' →
          L.partner y = y' ∧ L.vertexMap y = φ' * g.vertexMap x * φ⁻¹ := by
  obtain ⟨L, q', rfl, h⟩ := p.exists_gluing hFG q e π
  exact ⟨L, q', rfl, isFlip_iff.2 ⟨hF, hG, hFG, e, π, h⟩, h⟩

end Exists

/-- Bijections of two complements and of the rest are parts of one bijection. -/
theorem exists_equiv {J : Type*} {σ' : Type*} (f : J ↪ σ) (f' : J ↪ σ')
    (ε : {s // s ∉ Set.range f} ≃ {s // s ∉ Set.range f'}) :
    ∃ E : σ ≃ σ', (∀ j, E (f j) = f' j) ∧ ∀ s, E s.1 = ε s := by
  classical
  refine ⟨(sumCompl (· ∈ Set.range f)).symm.trans
    ((sumCongr ((ofInjective f f.injective).symm.trans (ofInjective f' f'.injective)) ε).trans
      (sumCompl (· ∈ Set.range f'))), fun j => ?_, fun s => ?_⟩
  · have h : (sumCompl (· ∈ Set.range f)).symm (f j) = .inl ⟨f j, j, rfl⟩ :=
      sumCompl_symm_apply_of_pos _
    have h' : (ofInjective f f.injective).symm ⟨f j, j, rfl⟩ = j :=
      (ofInjective f f.injective).symm_apply_apply j
    simp [h, h']
  · have h : (sumCompl (· ∈ Set.range f)).symm s.1 = .inr s := sumCompl_symm_apply_of_neg _
    simp [h]

/-- A function can be given on the image of an embedding and on its complement. -/
theorem exists_fun {J A : Type*} (f : J ↪ σ) (a : J → A) (b : {s // s ∉ Set.range f} → A) :
    ∃ c : σ → A, (∀ j, c (f j) = a j) ∧ ∀ s, c s.1 = b s := by
  classical
  refine ⟨fun s => if h : s ∈ Set.range f then a h.choose else b ⟨s, h⟩, fun j => ?_, fun s => ?_⟩
  · have h : f j ∈ Set.range f := ⟨j, rfl⟩
    simp only [h, dif_pos, f.injective h.choose_spec]
  · simp only [s.2, dif_neg, not_false_iff]

/-- **The gluing after a flip is determined** by the old gluing and the patch, up to isomorphism. -/
theorem IsFlip.isIso {σ' : Type*} {g : TetrahedralGluing τ} {L : TetrahedralGluing σ}
    {L' : TetrahedralGluing σ'} {p : Patch g F} {q : Patch L G} {q' : Patch L' G} (h : IsFlip p q)
    (h' : IsFlip p q') : L.IsIso L' := by
  obtain ⟨-, -, hFG, e, π, h⟩ := isFlip_iff.1 h
  obtain ⟨-, -, -, e', π', h'⟩ := isFlip_iff.1 h'
  obtain ⟨E, hE, hE'⟩ := exists_equiv q.tetrahedron q'.tetrahedron (e.symm.trans e')
  obtain ⟨P, hP, hP'⟩ := exists_fun q.tetrahedron (fun j => (q.name j).trans (q'.name j).symm)
    fun s => π' (e.symm s) * (π (e.symm s))⁻¹
  have key {x y φ} (hx : Replaces p.toFacets q.toFacets e π x y φ) :
      Replaces p.toFacets q'.toFacets e' π' x (E y.1, P y.1 y.2) (P y.1 * φ) := by
    cases hx with
    | outside t a =>
      have h1 : E (e t) = e' t := by simp [hE']
      have h2 : P (e t) = π' t * (π t)⁻¹ := by simp [hP']
      rw [h1, h2]
      simpa using Replaces.outside (q := q'.toFacets) (e := e') (π := π') t a
    | border i j a φ ha hφ =>
      rw [hE, hP]
      exact .border i j a ((q.name j).trans (q'.name j).symm * φ) ha fun c => by simp [hφ]
  refine ⟨E, P, fun f => ?_⟩
  by_cases hf : q.toFacets.IsInner f
  · obtain ⟨s, a⟩ := f
    obtain ⟨i, j, rfl, hj⟩ := hf
    have hc : exchange (q'.name i) (q'.name j) =
        P (q.tetrahedron j) * exchange (q.name i) (q.name j) * (P (q.tetrahedron i))⁻¹ := by
      rw [hP, hP]
      refine (eq_exchange fun c => ?_).symm
      simp [name_exchange, Perm.inv_def]
    have hi : (q'.name i (P (q.tetrahedron i) a) : Fin 5) = j := by simp [hP, hj]
    obtain ⟨h1, h2⟩ := Patch.partner_eq hj
    obtain ⟨h3, h4⟩ := Patch.partner_eq hi
    rw [h1, h2, hE, h3, h4, hE, hc]
    simp
  · obtain ⟨x, φ, hx⟩ := exists_replaces (q := p.toFacets) (e := e.symm)
        (π := fun s => (π (e.symm s))⁻¹) hFG.symm hf
    have hx := Replaces.comm.2 ((inv_inv φ).symm ▸ hx)
    obtain ⟨y, φ', hy⟩ := exists_replaces (q := q.toFacets) (e := e) (π := π) hFG
      (mt Patch.isInner_partner_iff.1 (Replaces.not_isInner hFG hx))
    obtain ⟨h1, h2⟩ := h _ _ _ _ _ hx hy
    obtain ⟨h3, h4⟩ := h' _ _ _ _ _ (key hx) (key hy)
    rw [h1, h2, h3, h4]
    exact ⟨rfl, by group⟩

end Published2.GluingFlip
