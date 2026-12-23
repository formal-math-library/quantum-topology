/-
Relative Crane–Yetter state sums of complexes with two embedded ends, and their gluing.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.Colouring

/-!
# Gluing of relative Crane–Yetter state sums

A complex `K` with two order embeddings of a complex `L` has a relative state sum: a matrix on
the states of `L`, the product of the dimensions leaving out the triangles of the top end. It is
the state sum of a cylinder without its power of `D`. If `K` is the union of two complexes that
meet in a copy of `L`, its state sum is the product of their state sums.

For the complex of a triangulation the maps of ordered simplices, the states and their
restrictions are `CraneYetter.mapTriangle`, `CraneYetter.mapTetrahedron`, `CraneYetter.State` and
`CraneYetter.restrictState` by definition (`cylinderOperator_eq_relStateSum` holds by `rfl`).

## Main results

* `LatticeConjectures.relStateSum`: the relative state sum.
* `LatticeConjectures.cylinderOperator_eq_relStateSum`: the operator of a cylinder.
* `LatticeConjectures.relStateSum_level`: the state sum of a copy of `L` is the identity.
* `LatticeConjectures.relStateSum_mul`: gluing.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

namespace LatticeConjectures

section Ordered

variable {U V : Type*} [LinearOrder U] [LinearOrder V] {L : PreAbstractSimplicialComplex U}
  {K : PreAbstractSimplicialComplex V}

/-- The image of an ordered triangle under an order embedding of complexes. -/
def triangleMap (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)
    (t : L.OrdTriangle) : K.OrdTriangle :=
  ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2), φ.strictMono t.2.1, φ.strictMono t.2.2.1, by
    have h := hφ _ t.2.2.2
    simp only [Finset.map_insert, Finset.map_singleton] at h
    exact h⟩

/-- The image of an ordered tetrahedron under an order embedding of complexes. -/
def tetrahedronMap (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)
    (t : L.OrdTetrahedron) : K.OrdTetrahedron :=
  ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2.1, φ t.1.2.2.2), φ.strictMono t.2.1, φ.strictMono t.2.2.1,
    φ.strictMono t.2.2.2.1, by
      have h := hφ _ t.2.2.2.2
      simp only [Finset.map_insert, Finset.map_singleton] at h
      exact h⟩

/-- The image of an ordered four-simplex under an order embedding of complexes. -/
def fourSimplexMap (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)
    (t : L.OrdFourSimplex) : K.OrdFourSimplex :=
  ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2.1, φ t.1.2.2.2.1, φ t.1.2.2.2.2), φ.strictMono t.2.1,
    φ.strictMono t.2.2.1, φ.strictMono t.2.2.2.1, φ.strictMono t.2.2.2.2.1, by
      have h := hφ _ t.2.2.2.2.2
      simp only [Finset.map_insert, Finset.map_singleton] at h
      exact h⟩

variable (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)

/-- Different triangles have different images. -/
theorem triangleMap_injective : Function.Injective (triangleMap φ hφ) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [triangleMap, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  exact Subtype.ext (Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2))

/-- Different tetrahedra have different images. -/
theorem tetrahedronMap_injective : Function.Injective (tetrahedronMap φ hφ) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [tetrahedronMap, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  exact Subtype.ext (Prod.ext h'.1 (Prod.ext h'.2.1 (Prod.ext h'.2.2.1 h'.2.2.2)))

/-- Different four-simplices have different images. -/
theorem fourSimplexMap_injective : Function.Injective (fourSimplexMap φ hφ) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [fourSimplexMap, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  exact Subtype.ext (Prod.ext h'.1 (Prod.ext h'.2.1 (Prod.ext h'.2.2.1
    (Prod.ext h'.2.2.2.1 h'.2.2.2.2))))

/-- A vertex of the image of a simplex is the image of one of its vertices. -/
theorem exists_apply_eq_of_mem {t : Finset U} {s : Finset V} (hs : t.map φ.toEmbedding = s)
    {x : V} (hx : x ∈ s) : ∃ a, φ a = x := by
  rw [← hs, Finset.mem_map] at hx
  obtain ⟨a, -, ha⟩ := hx
  exact ⟨a, ha⟩

/-- A triangle on the image of a simplex is the image of a triangle. -/
theorem mem_range_triangleMap {t : Finset U} (ht : t ∈ L.faces) (σ : K.OrdTriangle)
    (h : t.map φ.toEmbedding = {σ.1.1, σ.1.2.1, σ.1.2.2}) :
    σ ∈ Set.range (triangleMap φ hφ) := by
  obtain ⟨a, ha⟩ := exists_apply_eq_of_mem φ h (x := σ.1.1) (by simp)
  obtain ⟨b, hb⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.1) (by simp)
  obtain ⟨c, hc⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2) (by simp)
  have he : t = {a, b, c} := Finset.map_injective φ.toEmbedding (by simp [h, ha, hb, hc])
  exact ⟨⟨(a, b, c), φ.lt_iff_lt.1 (ha ▸ hb ▸ σ.2.1), φ.lt_iff_lt.1 (hb ▸ hc ▸ σ.2.2.1), he ▸ ht⟩,
    Subtype.ext (Prod.ext ha (Prod.ext hb hc))⟩

/-- A tetrahedron on the image of a simplex is the image of a tetrahedron. -/
theorem mem_range_tetrahedronMap {t : Finset U} (ht : t ∈ L.faces) (σ : K.OrdTetrahedron)
    (h : t.map φ.toEmbedding = {σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2}) :
    σ ∈ Set.range (tetrahedronMap φ hφ) := by
  obtain ⟨a, ha⟩ := exists_apply_eq_of_mem φ h (x := σ.1.1) (by simp)
  obtain ⟨b, hb⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.1) (by simp)
  obtain ⟨c, hc⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2.1) (by simp)
  obtain ⟨d, hd⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2.2) (by simp)
  have he : t = {a, b, c, d} := Finset.map_injective φ.toEmbedding (by simp [h, ha, hb, hc, hd])
  exact ⟨⟨(a, b, c, d), φ.lt_iff_lt.1 (ha ▸ hb ▸ σ.2.1), φ.lt_iff_lt.1 (hb ▸ hc ▸ σ.2.2.1),
    φ.lt_iff_lt.1 (hc ▸ hd ▸ σ.2.2.2.1), he ▸ ht⟩,
    Subtype.ext (Prod.ext ha (Prod.ext hb (Prod.ext hc hd)))⟩

/-- A four-simplex on the image of a simplex is the image of a four-simplex. -/
theorem mem_range_fourSimplexMap {t : Finset U} (ht : t ∈ L.faces) (σ : K.OrdFourSimplex)
    (h : t.map φ.toEmbedding = {σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2.1, σ.1.2.2.2.2}) :
    σ ∈ Set.range (fourSimplexMap φ hφ) := by
  obtain ⟨a, ha⟩ := exists_apply_eq_of_mem φ h (x := σ.1.1) (by simp)
  obtain ⟨b, hb⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.1) (by simp)
  obtain ⟨c, hc⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2.1) (by simp)
  obtain ⟨d, hd⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2.2.1) (by simp)
  obtain ⟨e, he'⟩ := exists_apply_eq_of_mem φ h (x := σ.1.2.2.2.2) (by simp)
  have he : t = {a, b, c, d, e} :=
    Finset.map_injective φ.toEmbedding (by simp [h, ha, hb, hc, hd, he'])
  exact ⟨⟨(a, b, c, d, e), φ.lt_iff_lt.1 (ha ▸ hb ▸ σ.2.1), φ.lt_iff_lt.1 (hb ▸ hc ▸ σ.2.2.1),
    φ.lt_iff_lt.1 (hc ▸ hd ▸ σ.2.2.2.1), φ.lt_iff_lt.1 (hd ▸ he' ▸ σ.2.2.2.2.1), he ▸ ht⟩,
    Subtype.ext (Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext hd he'))))⟩

end Ordered

section States

variable {U V : Type*} [LinearOrder U] [LinearOrder V] {L : PreAbstractSimplicialComplex U}
  {K : PreAbstractSimplicialComplex V} {I : Type*} {ι : I → I → I → I → Type*}

/-- The states of a complex: a label on every triangle and an index at every tetrahedron. For
the complex of a triangulation these are the states `CraneYetter.State`. -/
abbrev ComplexState (K : PreAbstractSimplicialComplex V) {I : Type*}
    (ι : I → I → I → I → Type*) : Type _ :=
  Σ l : K.OrdTriangle → I, ∀ τ : K.OrdTetrahedron,
    ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)

/-- A complex on finitely many vertices has finitely many states. -/
noncomputable instance [Finite V] [Finite I] [∀ a b c d, Finite (ι a b c d)] :
    Fintype (ComplexState K ι) :=
  Fintype.ofFinite _

/-- The restriction of a state along an order embedding of complexes. -/
def ComplexState.restrict (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)
    (s : ComplexState K ι) : ComplexState L ι :=
  ⟨fun t => s.1 (triangleMap φ hφ t), fun τ => s.2 (tetrahedronMap φ hφ τ)⟩

/-- The index of a state at a tetrahedron, together with its labels. -/
def ComplexState.index (s : ComplexState K ι) (τ : K.OrdTetrahedron) :
    Σ a b c d, ι a b c d :=
  ⟨_, _, _, _, s.2 τ⟩

/-- A state is determined by its labels and its indices. -/
theorem ComplexState.ext' {s s' : ComplexState K ι} (hl : s.1 = s'.1)
    (hi : ∀ τ, s.index τ = s'.index τ) : s = s' := by
  obtain ⟨l, b⟩ := s
  obtain ⟨l', b'⟩ := s'
  obtain rfl : l = l' := hl
  refine Sigma.ext rfl (heq_of_eq (funext fun τ => ?_))
  simpa [ComplexState.index] using hi τ

/-- An index with prescribed labels is an index of these labels. -/
theorem exists_index_eq {a b c d : I} {q : Σ a b c d, ι a b c d} (ha : q.1 = a)
    (hb : q.2.1 = b) (hc : q.2.2.1 = c) (hd : q.2.2.2.1 = d) :
    ∃ x : ι a b c d, (⟨a, b, c, d, x⟩ : Σ a b c d, ι a b c d) = q := by
  subst ha hb hc hd
  exact ⟨_, rfl⟩

/-- Labels and indices with these labels form a state. -/
theorem ComplexState.exists_of_index (l : K.OrdTriangle → I)
    (q : K.OrdTetrahedron → Σ a b c d, ι a b c d)
    (hq : ∀ τ, (q τ).1 = l τ.face3 ∧ (q τ).2.1 = l τ.face1 ∧ (q τ).2.2.1 = l τ.face2 ∧
      (q τ).2.2.2.1 = l τ.face0) :
    ∃ s : ComplexState K ι, s.1 = l ∧ ∀ τ, s.index τ = q τ := by
  choose x hx using fun τ => exists_index_eq (hq τ).1 (hq τ).2.1 (hq τ).2.2.1 (hq τ).2.2.2
  exact ⟨⟨l, x⟩, rfl, hx⟩

end States

section Gluing

variable {V : Type*} [LinearOrder V] {K₁ K₂ K : PreAbstractSimplicialComplex V}

/-- The inclusion of a subcomplex maps simplices to simplices. -/
theorem map_refl_mem (h : ∀ s ∈ K₁.faces, s ∈ K.faces) :
    ∀ s ∈ K₁.faces, s.map (RelEmbedding.refl (α := V) (· ≤ ·)).toEmbedding ∈ K.faces :=
  fun s hs => by simpa using h s hs

variable {I : Type*} {ι : I → I → I → I → Type*}

/-- The restriction of a state to a subcomplex. -/
def ComplexState.part (h : ∀ s ∈ K₁.faces, s ∈ K.faces) (s : ComplexState K ι) :
    ComplexState K₁ ι :=
  s.restrict (RelEmbedding.refl (· ≤ ·)) (map_refl_mem h)

variable {U : Type*} [LinearOrder U] {L : PreAbstractSimplicialComplex U}
  (h₁ : ∀ s ∈ K₁.faces, s ∈ K.faces) (h₂ : ∀ s ∈ K₂.faces, s ∈ K.faces)
  (hK : ∀ s ∈ K.faces, s ∈ K₁.faces ∨ s ∈ K₂.faces)
  (φ : U ↪o V) (hφ₁ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K₁.faces)
  (hφ₂ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K₂.faces)
  (hinter : ∀ s ∈ K₁.faces, s ∈ K₂.faces → ∃ t ∈ L.faces, t.map φ.toEmbedding = s)

include hK in
/-- A state is determined by its restrictions to two subcomplexes that cover the complex. -/
theorem ComplexState.part_injective :
    Function.Injective fun s : ComplexState K ι => (s.part h₁, s.part h₂) := by
  intro s s' h
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj h
  refine ComplexState.ext' (funext fun t => ?_) fun τ => ?_
  · rcases hK _ t.2.2.2 with ht | ht
    · exact congrFun (congrArg Sigma.fst e₁) ⟨t.1, t.2.1, t.2.2.1, ht⟩
    · exact congrFun (congrArg Sigma.fst e₂) ⟨t.1, t.2.1, t.2.2.1, ht⟩
  · rcases hK _ τ.2.2.2.2 with ht | ht
    · exact congrArg (fun r : ComplexState K₁ ι =>
        r.index ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, ht⟩) e₁
    · exact congrArg (fun r : ComplexState K₂ ι =>
        r.index ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, ht⟩) e₂

include hinter hφ₁ hφ₂ in
/-- Two states that agree on the common copy agree at the common triangles. -/
theorem label_eq_of_restrict_eq {s₁ : ComplexState K₁ ι} {s₂ : ComplexState K₂ ι}
    (h : s₁.restrict φ hφ₁ = s₂.restrict φ hφ₂) {t₁ : K₁.OrdTriangle} {t₂ : K₂.OrdTriangle}
    (ht : t₁.1 = t₂.1) : s₁.1 t₁ = s₂.1 t₂ := by
  obtain ⟨t, hL, e⟩ := hinter _ t₁.2.2.2 (ht ▸ t₂.2.2.2)
  obtain ⟨u, hu⟩ := mem_range_triangleMap φ hφ₁ hL t₁ e
  obtain rfl : triangleMap φ hφ₂ u = t₂ := Subtype.ext ((congrArg Subtype.val hu).trans ht)
  subst hu
  exact congrFun (congrArg Sigma.fst h) u

include hinter hφ₁ hφ₂ in
/-- Two states that agree on the common copy agree at the common tetrahedra. -/
theorem index_eq_of_restrict_eq {s₁ : ComplexState K₁ ι} {s₂ : ComplexState K₂ ι}
    (h : s₁.restrict φ hφ₁ = s₂.restrict φ hφ₂) {t₁ : K₁.OrdTetrahedron}
    {t₂ : K₂.OrdTetrahedron} (ht : t₁.1 = t₂.1) : s₁.index t₁ = s₂.index t₂ := by
  obtain ⟨t, hL, e⟩ := hinter _ t₁.2.2.2.2 (ht ▸ t₂.2.2.2.2)
  obtain ⟨u, hu⟩ := mem_range_tetrahedronMap φ hφ₁ hL t₁ e
  obtain rfl : tetrahedronMap φ hφ₂ u = t₂ := Subtype.ext ((congrArg Subtype.val hu).trans ht)
  subst hu
  exact congrArg (fun r : ComplexState L ι => r.index u) h

include hK hinter in
/-- States of two subcomplexes that agree on their common copy extend to the union. -/
theorem ComplexState.exists_part_eq (s₁ : ComplexState K₁ ι) (s₂ : ComplexState K₂ ι)
    (h : s₁.restrict φ hφ₁ = s₂.restrict φ hφ₂) :
    ∃ s : ComplexState K ι, s.part h₁ = s₁ ∧ s.part h₂ = s₂ := by
  classical
  let l : K.OrdTriangle → I := fun t =>
    if ht : {t.1.1, t.1.2.1, t.1.2.2} ∈ K₁.faces then s₁.1 ⟨t.1, t.2.1, t.2.2.1, ht⟩
    else s₂.1 ⟨t.1, t.2.1, t.2.2.1, (hK _ t.2.2.2).resolve_left ht⟩
  have l₁ : ∀ t : K₁.OrdTriangle, l (triangleMap _ (map_refl_mem h₁) t) = s₁.1 t :=
    fun t => dif_pos t.2.2.2
  have l₂ : ∀ t : K₂.OrdTriangle, l (triangleMap _ (map_refl_mem h₂) t) = s₂.1 t := fun t =>
    if ht : {t.1.1, t.1.2.1, t.1.2.2} ∈ K₁.faces then
      (dif_pos ht).trans (label_eq_of_restrict_eq φ hφ₁ hφ₂ hinter h rfl)
    else dif_neg ht
  let q : K.OrdTetrahedron → Σ a b c d, ι a b c d := fun τ =>
    if ht : {τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2} ∈ K₁.faces then
      s₁.index ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, ht⟩
    else s₂.index ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, (hK _ τ.2.2.2.2).resolve_left ht⟩
  have q₁ : ∀ τ : K₁.OrdTetrahedron,
      q (tetrahedronMap _ (map_refl_mem h₁) τ) = s₁.index τ := fun τ => dif_pos τ.2.2.2.2
  have q₂ : ∀ τ : K₂.OrdTetrahedron,
      q (tetrahedronMap _ (map_refl_mem h₂) τ) = s₂.index τ := fun τ =>
    if ht : {τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2} ∈ K₁.faces then
      (dif_pos ht).trans (index_eq_of_restrict_eq φ hφ₁ hφ₂ hinter h rfl)
    else dif_neg ht
  obtain ⟨s, hl, hs⟩ := ComplexState.exists_of_index l q (by
    intro τ
    rcases hK _ τ.2.2.2.2 with ht | ht
    · let σ : K₁.OrdTetrahedron := ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, ht⟩
      rw [show q τ = s₁.index σ from q₁ σ]
      exact ⟨(l₁ σ.face3).symm, (l₁ σ.face1).symm, (l₁ σ.face2).symm, (l₁ σ.face0).symm⟩
    · let σ : K₂.OrdTetrahedron := ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, ht⟩
      rw [show q τ = s₂.index σ from q₂ σ]
      exact ⟨(l₂ σ.face3).symm, (l₂ σ.face1).symm, (l₂ σ.face2).symm, (l₂ σ.face0).symm⟩)
  exact ⟨s, ComplexState.ext' (funext fun t => (congrFun hl _).trans (l₁ t))
      fun τ => (hs _).trans (q₁ τ),
    ComplexState.ext' (funext fun t => (congrFun hl _).trans (l₂ t))
      fun τ => (hs _).trans (q₂ τ)⟩

end Gluing

section StateSum

variable {U V : Type*} [LinearOrder U] [LinearOrder V] {L : PreAbstractSimplicialComplex U}
  {K : PreAbstractSimplicialComplex V}
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → I → Type*}
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (pos : (Fin 5 → V) → Prop)

open Classical in
/-- The weight of a state relative to the top end `top`: the dimensions of the labels off the
top end times the symbols of the four-simplices. -/
noncomputable def relWeight (top : U ↪o V) (ht : ∀ s ∈ L.faces, s.map top.toEmbedding ∈ K.faces)
    (s : ComplexState K ι) : k :=
  (∏ᶠ t : K.OrdTriangle,
      if t ∈ Set.range (triangleMap top ht) then 1 else ribbonScalarDim k θ (S (s.1 t))) *
    ∏ᶠ ξ : K.OrdFourSimplex,
      CraneYetter.IsInvariantValue.symbol k θ S
        (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ (pos ξ.toFun)

open Classical in
/-- The state sum of the complex `K` with the ends `bot` and `top`, as a matrix on the states
of `L`, without a power of `D`. -/
noncomputable def relStateSum (bot top : U ↪o V)
    (hb : ∀ s ∈ L.faces, s.map bot.toEmbedding ∈ K.faces)
    (ht : ∀ s ∈ L.faces, s.map top.toEmbedding ∈ K.faces) :
    Matrix (ComplexState L ι) (ComplexState L ι) k :=
  Matrix.of fun γ β => ∑ᶠ s : ComplexState K ι,
    if s.restrict top ht = γ ∧ s.restrict bot hb = β then relWeight k θ S B pos top ht s else 0

variable {k θ S B pos}

/-- The operator of a cylinder is its relative state sum times a power of `D`. -/
theorem cylinderOperator_eq_relStateSum {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    CraneYetter.cylinderOperator k θ S B Z ε =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
          (((Z.toTriangulationB.numVertices : ℤ) - T.numVertices) -
            ((Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
              Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge)) •
        relStateSum (L := T.complex.toPreAbstractSimplicialComplex)
          (K := Z.toTriangulationB.complex.toPreAbstractSimplicialComplex) k θ S B
          (fun f => ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = f i) ∧ ε.sign t = 1)
          Z.bottom Z.top Z.bottom_mem Z.top_mem := rfl

/-- The state sum depends on the complex and the ends alone. -/
theorem relStateSum_congr {K' : PreAbstractSimplicialComplex V} (h : K = K')
    {bot top bot' top' : U ↪o V} (eb : bot = bot') (et : top = top')
    (hb : ∀ s ∈ L.faces, s.map bot.toEmbedding ∈ K.faces)
    (ht : ∀ s ∈ L.faces, s.map top.toEmbedding ∈ K.faces)
    (hb' : ∀ s ∈ L.faces, s.map bot'.toEmbedding ∈ K'.faces)
    (ht' : ∀ s ∈ L.faces, s.map top'.toEmbedding ∈ K'.faces) :
    relStateSum k θ S B pos bot top hb ht = relStateSum k θ S B pos bot' top' hb' ht' := by
  subst h eb et
  rfl

open Classical in
/-- The state sum of a complex that is a copy of `L` without four-simplices is the identity. -/
theorem relStateSum_level (φ : U ↪o V) (hφ : ∀ s ∈ L.faces, s.map φ.toEmbedding ∈ K.faces)
    (hK : ∀ s ∈ K.faces, ∃ t ∈ L.faces, t.map φ.toEmbedding = s) [IsEmpty L.OrdFourSimplex] :
    relStateSum k θ S B pos φ φ hφ hφ = 1 := by
  have htri : ∀ t : K.OrdTriangle, t ∈ Set.range (triangleMap φ hφ) := fun t => by
    obtain ⟨u, hu, e⟩ := hK _ t.2.2.2
    exact mem_range_triangleMap φ hφ hu t e
  have htet : ∀ t : K.OrdTetrahedron, t ∈ Set.range (tetrahedronMap φ hφ) := fun t => by
    obtain ⟨u, hu, e⟩ := hK _ t.2.2.2.2
    exact mem_range_tetrahedronMap φ hφ hu t e
  have : IsEmpty K.OrdFourSimplex := ⟨fun ξ => by
    obtain ⟨u, hu, e⟩ := hK _ ξ.2.2.2.2.2
    obtain ⟨ζ, -⟩ := mem_range_fourSimplexMap φ hφ hu ξ e
    exact isEmptyElim ζ⟩
  have hinj : Function.Injective (ComplexState.restrict (ι := ι) φ hφ) := fun s s' h => by
    refine ComplexState.ext' (funext fun t => ?_) fun τ => ?_
    · obtain ⟨u, rfl⟩ := htri t
      exact congrFun (congrArg Sigma.fst h) u
    · obtain ⟨u, rfl⟩ := htet τ
      exact congrArg (fun r : ComplexState L ι => r.index u) h
  choose gt hgt using htri
  choose gq hgq using htet
  have hw : ∀ s : ComplexState K ι, relWeight k θ S B pos φ hφ s = 1 := fun s => by
    rw [relWeight, finprod_eq_one_of_forall_eq_one, one_mul, finprod_of_isEmpty]
    exact fun t => if_pos ⟨gt t, hgt t⟩
  ext γ β
  obtain ⟨s, hs1, hs2⟩ := ComplexState.exists_of_index (fun t => γ.1 (gt t))
    (fun τ => γ.index (gq τ)) (fun τ => by
      have hf : ∀ (t : K.OrdTriangle) (u : L.OrdTriangle), triangleMap φ hφ u = t →
          gt t = u := fun t u e => triangleMap_injective φ hφ ((hgt t).trans e.symm)
      refine ⟨congrArg γ.1 (hf _ _ ?_).symm, congrArg γ.1 (hf _ _ ?_).symm,
        congrArg γ.1 (hf _ _ ?_).symm, congrArg γ.1 (hf _ _ ?_).symm⟩ <;>
        (conv_rhs => rw [← hgq τ]) <;> rfl)
  have hs : s.restrict φ hφ = γ := by
    refine ComplexState.ext' (funext fun u => ?_) fun u => ?_
    · exact (congrFun hs1 _).trans
        (congrArg γ.1 (triangleMap_injective φ hφ (hgt (triangleMap φ hφ u))))
    · exact (hs2 _).trans
        (congrArg γ.index (tetrahedronMap_injective φ hφ (hgq (tetrahedronMap φ hφ u))))
  rw [relStateSum, Matrix.of_apply, finsum_eq_single _ s fun s' hne =>
    if_neg fun h => hne (hinj (h.1.trans hs.symm)), hs, hw, Matrix.one_apply]
  simp

variable [Finite V] {K₁ K₂ : PreAbstractSimplicialComplex V}
  (h₁ : ∀ s ∈ K₁.faces, s ∈ K.faces) (h₂ : ∀ s ∈ K₂.faces, s ∈ K.faces)
  (hK : ∀ s ∈ K.faces, s ∈ K₁.faces ∨ s ∈ K₂.faces)
  {bot mid top : U ↪o V} (hb : ∀ s ∈ L.faces, s.map bot.toEmbedding ∈ K₂.faces)
  (hm₁ : ∀ s ∈ L.faces, s.map mid.toEmbedding ∈ K₁.faces)
  (hm₂ : ∀ s ∈ L.faces, s.map mid.toEmbedding ∈ K₂.faces)
  (ht : ∀ s ∈ L.faces, s.map top.toEmbedding ∈ K₁.faces)
  (hinter : ∀ s ∈ K₁.faces, s ∈ K₂.faces → ∃ t ∈ L.faces, t.map mid.toEmbedding = s)

include hK hinter hm₁ hm₂ in
/-- The weight of a state of a union is the product of the weights of its two parts. -/
theorem relWeight_union [IsEmpty L.OrdFourSimplex] (ht' : ∀ s ∈ L.faces,
      s.map top.toEmbedding ∈ K.faces) (s : ComplexState K ι) :
    relWeight k θ S B pos top ht' s = relWeight k θ S B pos top ht (s.part h₁) *
      relWeight k θ S B pos mid hm₂ (s.part h₂) := by
  classical
  have := Fintype.ofFinite K.OrdTriangle
  have := Fintype.ofFinite K₁.OrdTriangle
  have := Fintype.ofFinite K₂.OrdTriangle
  have := Fintype.ofFinite K.OrdFourSimplex
  have := Fintype.ofFinite K₁.OrdFourSimplex
  have := Fintype.ofFinite K₂.OrdFourSimplex
  let i₁ := triangleMap (K := K) _ (map_refl_mem h₁)
  let i₂ := triangleMap (K := K) _ (map_refl_mem h₂)
  have meet : ∀ t₁ t₂, i₁ t₁ = i₂ t₂ → t₂ ∈ Set.range (triangleMap mid hm₂) := fun t₁ t₂ e => by
    have e' : t₁.1 = t₂.1 := congrArg Subtype.val e
    obtain ⟨u, hu, eu⟩ := hinter _ t₁.2.2.2 (e' ▸ t₂.2.2.2)
    exact mem_range_triangleMap mid hm₂ hu t₂ (e' ▸ eu)
  have bij : Function.Bijective (Sum.elim i₁
      fun t : {t // t ∉ Set.range (triangleMap mid hm₂)} => i₂ t.1) := by
    refine ⟨Function.Injective.sumElim (triangleMap_injective _ _)
      ((triangleMap_injective _ _).comp Subtype.val_injective)
      fun a b e => b.2 (meet a b.1 e), fun t => ?_⟩
    by_cases h : {t.1.1, t.1.2.1, t.1.2.2} ∈ K₁.faces
    · exact ⟨.inl ⟨t.1, t.2.1, t.2.2.1, h⟩, rfl⟩
    · refine ⟨.inr ⟨⟨t.1, t.2.1, t.2.2.1, (hK _ t.2.2.2).resolve_left h⟩, ?_⟩, rfl⟩
      rintro ⟨u, hu⟩
      have e : (triangleMap mid hm₂ u).1 = t.1 := congrArg Subtype.val hu
      exact h (e ▸ (triangleMap mid hm₁ u).2.2.2)
  have bij4 : Function.Bijective (Sum.elim (fourSimplexMap (K := K) _ (map_refl_mem h₁))
      (fourSimplexMap (K := K) _ (map_refl_mem h₂))) := by
    refine ⟨Function.Injective.sumElim (fourSimplexMap_injective _ _)
      (fourSimplexMap_injective _ _) fun a b e => ?_, fun t => ?_⟩
    · have e' : a.1 = b.1 := congrArg Subtype.val e
      obtain ⟨u, hu, eu⟩ := hinter _ a.2.2.2.2.2 (e' ▸ b.2.2.2.2.2)
      obtain ⟨ζ, -⟩ := mem_range_fourSimplexMap mid hm₁ hu a eu
      exact isEmptyElim ζ
    · rcases hK _ t.2.2.2.2.2 with h | h
      · exact ⟨.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, h⟩, rfl⟩
      · exact ⟨.inr ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, h⟩, rfl⟩
  have top₁ : ∀ t, i₁ t ∈ Set.range (triangleMap top ht') ↔
      t ∈ Set.range (triangleMap top ht) := fun t =>
    ⟨fun ⟨u, hu⟩ => ⟨u, triangleMap_injective (RelEmbedding.refl (· ≤ ·)) (map_refl_mem h₁) hu⟩,
      fun ⟨u, hu⟩ => ⟨u, congrArg i₁ hu⟩⟩
  have top₂ : ∀ t, t ∉ Set.range (triangleMap mid hm₂) →
      i₂ t ∉ Set.range (triangleMap top ht') := fun t h ⟨u, hu⟩ =>
    h (meet (triangleMap top ht u) t hu)
  simp only [relWeight, finprod_eq_prod_of_fintype]
  rw [← bij.prod_comp, ← bij4.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [mul_mul_mul_comm]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases h : t ∈ Set.range (triangleMap top ht)
    · rw [if_pos h]
      exact if_pos ((top₁ t).2 h)
    · rw [if_neg h]
      exact if_neg fun h' => h ((top₁ t).1 h')
  · congr 1
    rw [show (∏ t : K₂.OrdTriangle, if t ∈ Set.range (triangleMap mid hm₂) then (1 : k) else
        ribbonScalarDim k θ (S ((s.part h₂).1 t))) =
        ∏ t ∈ Finset.univ.filter (fun t => t ∉ Set.range (triangleMap mid hm₂)),
          ribbonScalarDim k θ (S ((s.part h₂).1 t)) by
      rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun t _ => (ite_not _ _ _).symm,
      Finset.prod_subtype (M := k) (p := fun t => t ∉ Set.range (triangleMap mid hm₂)) _
        fun t => by simp]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact if_neg (top₂ t.1 t.2)

include h₁ h₂ hK hinter in
/-- **Gluing**: the state sum of a union of two complexes that meet in a copy of `L` is the
product of their state sums. -/
theorem relStateSum_mul [Finite U] [Finite I] [∀ a b c d, Finite (ι a b c d)]
    [IsEmpty L.OrdFourSimplex] (hb' : ∀ s ∈ L.faces, s.map bot.toEmbedding ∈ K.faces)
    (ht' : ∀ s ∈ L.faces, s.map top.toEmbedding ∈ K.faces) :
    relStateSum k θ S B pos bot top hb' ht' =
      relStateSum k θ S B pos mid top hm₁ ht * relStateSum k θ S B pos bot mid hb hm₂ := by
  classical
  ext γ β
  simp only [Matrix.mul_apply, relStateSum, Matrix.of_apply, finsum_eq_sum_of_fintype,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := ComplexState L ι)]
  let P : ComplexState K₁ ι × ComplexState K₂ ι → Prop := fun p =>
    p.1.restrict mid hm₁ = p.2.restrict mid hm₂
  let F : ComplexState K₁ ι × ComplexState K₂ ι → k := fun p =>
    if p.1.restrict top ht = γ ∧ p.2.restrict bot hb = β then
      relWeight k θ S B pos top ht p.1 * relWeight k θ S B pos mid hm₂ p.2 else 0
  trans ∑ p, if P p then F p else 0
  · refine Eq.trans ?_ (Finset.sum_filter P F)
    refine Finset.sum_bij (fun s _ => (s.part h₁, s.part h₂)) (fun s _ => ?_)
      (fun s _ s' _ e => ComplexState.part_injective h₁ h₂ hK e) (fun p hp => ?_) fun s _ => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · obtain ⟨s, e₁, e₂⟩ := ComplexState.exists_part_eq h₁ h₂ hK mid hm₁ hm₂ hinter p.1 p.2
        (Finset.mem_filter.1 hp).2
      exact ⟨s, Finset.mem_univ _, Prod.ext e₁ e₂⟩
    · simp only [F]
      rw [← relWeight_union h₁ h₂ hK hm₁ hm₂ ht hinter ht']
      rfl
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ => ?_
    simp only [F, P, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_eq_single (s₁.restrict mid hm₁)]
    · split_ifs <;> simp_all
    · intro δ _ hδ
      split_ifs <;> simp_all
    · simp

end StateSum

end LatticeConjectures
