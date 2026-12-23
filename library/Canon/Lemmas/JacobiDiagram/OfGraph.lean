import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Canon.Lemmas.LMO.TreeRelations
import Canon.Lemmas.LMO.CombGraft

/-!
# Uni-trivalent graphs as Jacobi diagrams without skeleton

The library holds two models of the uni-trivalent graphs taken modulo the antisymmetry and IHX
relations: the space `Jacobi.Space R L`, spanned by the graphs `Jacobi.Diagram V L` on a type `V`
of trivalent vertices and a type `L` of legs, and the algebra `JacobiAlgebra R Y` of the Jacobi
diagrams `JacobiDiagram (.twist 0) Y` without skeleton whose legs carry labels in `Y`. This file
maps the first model to the second, so that a relation proved among graphs holds among diagrams.

## Main definitions

* `JacobiDiagram.ofGraph e D`: the Jacobi diagram of the graph `D`, its leg `l` labelled `e l`.
* `JacobiAlgebra.ofDiagram R D`: the class of a diagram without skeleton in the algebra.
* `JacobiAlgebra.ofGraphSpace R e`: the linear map from `Jacobi.Space R (Fin m)` to
  `JacobiAlgebra R Y` that `ofGraph e` induces.

## Main results

* `JacobiAlgebra.ofDiagram_neg_of_isRelabel_swap`: exchanging any two slots of a trivalent vertex
  changes the sign of the class of a diagram.
* `JacobiAlgebra.ofDiagram_eq_add_of_isRelabel_swap`: the IHX relation in the form in which a
  half-edge exchanges its partner.
* `JacobiAlgebra.ofGraphSpace_relabelLegs`: renaming the legs of the graphs composes the labels.
* `JacobiAlgebra.ofGraphSpace_tree_comp_finRotate`: the image of the element `T_m` of Le, Murakami
  and Ohtsuki does not depend on the leg at which the cyclic order of its legs starts.
-/

noncomputable section

namespace JacobiDiagram

open HalfEdge

variable {Y : Type*} {n m : ℕ}

/-- The half-edge that a half-edge of a graph with the trivalent vertices `0, …, n - 1` and the
legs `0, …, m - 1` becomes when the leg `l` is given the label `e l`: the slot `i` of the vertex
`v` stays the slot `i` of the vertex `v`, and the leg `l` becomes the leg number `l` with the
label `e l`. -/
def ofGraphHalfEdge (n : ℕ) (e : Fin m → Y) :
    Jacobi.HalfEdge (Fin n) (Fin m) ↪ HalfEdge (.twist 0) Y where
  toFun
    | Sum.inl (v, i) => .inner v i
    | Sum.inr l => .leg (e l) l
  inj' := by
    rintro (⟨v, i⟩ | l) (⟨v', i'⟩ | l') h
    · simp only [inner.injEq] at h
      rw [Fin.ext h.1, h.2]
    · cases h
    · cases h
    · simp only [leg.injEq] at h
      rw [Fin.ext h.2]

/-- A slot of a vertex of a graph stays the same slot of the same vertex. -/
@[simp]
theorem ofGraphHalfEdge_inl (e : Fin m → Y) (v : Fin n) (i : Fin 3) :
    ofGraphHalfEdge n e (Sum.inl (v, i)) = .inner v i := rfl

/-- The leg `l` of a graph becomes the leg number `l` with the label `e l`. -/
@[simp]
theorem ofGraphHalfEdge_inr (e : Fin m → Y) (l : Fin m) :
    ofGraphHalfEdge n e (Sum.inr l) = .leg (e l) l := rfl

open Classical in
/-- The Jacobi diagram without skeleton of a graph with the trivalent vertices `0, …, n - 1` and
the legs `0, …, m - 1`, the leg `l` carrying the label `e l`: the same graph, with the same
cyclic order of the three slots at each vertex. -/
def ofGraph (e : Fin m → Y) (D : Jacobi.Diagram (Fin n) (Fin m)) : JacobiDiagram (.twist 0) Y where
  ends := Finset.univ.map (ofGraphHalfEdge n e)
  pair x := if h : ∃ a, ofGraphHalfEdge n e a = x then
    ofGraphHalfEdge n e (D.pair h.choose) else x
  pair_pair x := by
    by_cases h : ∃ a, ofGraphHalfEdge n e a = x
    · obtain ⟨a, rfl⟩ := h
      have h1 : ∃ b, ofGraphHalfEdge n e b = ofGraphHalfEdge n e a := ⟨a, rfl⟩
      have h2 : ∃ b, ofGraphHalfEdge n e b = ofGraphHalfEdge n e (D.pair h1.choose) := ⟨_, rfl⟩
      rw [dif_pos h1, dif_pos h2, (ofGraphHalfEdge n e).injective h2.choose_spec,
        (ofGraphHalfEdge n e).injective h1.choose_spec, D.pair_pair]
    · rw [dif_neg h, dif_neg h]
  pair_eq_self x := by
    by_cases h : ∃ a, ofGraphHalfEdge n e a = x
    · rw [dif_pos h]
      have hx : x ∈ Finset.univ.map (ofGraphHalfEdge n e) := by
        obtain ⟨a, rfl⟩ := h
        exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
      refine iff_of_false (fun h' => ?_) (fun h' => h' hx)
      exact D.pair_ne h.choose ((ofGraphHalfEdge n e).injective (h'.trans h.choose_spec.symm))
    · rw [dif_neg h]
      refine iff_of_true rfl fun hx => h ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨a, rfl⟩
  inner_mem v k k' h := by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
    rcases a with ⟨w, i⟩ | l
    · simp only [ofGraphHalfEdge_inl, inner.injEq] at ha
      exact Finset.mem_map.2 ⟨Sum.inl (w, k'), Finset.mem_univ _, by
        rw [ofGraphHalfEdge_inl, ha.1]⟩
    · cases ha

open Classical in
/-- The diagram of a graph joins the images of two half-edges that the graph joins. -/
theorem ofGraph_pair_apply (e : Fin m → Y) (D : Jacobi.Diagram (Fin n) (Fin m))
    (a : Jacobi.HalfEdge (Fin n) (Fin m)) :
    (ofGraph e D).pair (ofGraphHalfEdge n e a) = ofGraphHalfEdge n e (D.pair a) := by
  have h : ∃ b, ofGraphHalfEdge n e b = ofGraphHalfEdge n e a := ⟨a, rfl⟩
  change dite (∃ b, ofGraphHalfEdge n e b = ofGraphHalfEdge n e a) _ _ = _
  rw [dif_pos h, (ofGraphHalfEdge n e).injective h.choose_spec]

/-- The half-edges of the diagram of a graph are the images of the half-edges of the graph. -/
theorem mem_ends_ofGraph {e : Fin m → Y} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {x : HalfEdge (.twist 0) Y} :
    x ∈ (ofGraph e D).ends ↔ ∃ a, ofGraphHalfEdge n e a = x := by
  change x ∈ Finset.univ.map (ofGraphHalfEdge n e) ↔ _
  simp

/-- A renaming `σ` of half-edges that follows a bijection `g` of the half-edges of a graph
carries the diagram of `D` with the labels `e'` to the diagram of `D.map g` with the labels
`e`. -/
theorem isRelabel_ofGraph_map {e e' : Fin m → Y} (D : Jacobi.Diagram (Fin n) (Fin m))
    (g : Equiv.Perm (Jacobi.HalfEdge (Fin n) (Fin m))) (σ : Equiv.Perm (HalfEdge (.twist 0) Y))
    (h : ∀ a, σ (ofGraphHalfEdge n e' a) = ofGraphHalfEdge n e (g a)) :
    IsRelabel σ (ofGraph e' D) (ofGraph e (D.map g)) := by
  intro x
  by_cases hx : ∃ a, ofGraphHalfEdge n e' a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [h, ofGraph_pair_apply, ofGraph_pair_apply, h, Jacobi.Diagram.map_pair,
      Equiv.symm_apply_apply]
  · have h1 : (ofGraph e' D).pair x = x :=
      ((ofGraph e' D).pair_eq_self x).2 fun hm => hx (mem_ends_ofGraph.1 hm)
    have h2 : σ x ∉ (ofGraph e (D.map g)).ends := fun hm => by
      obtain ⟨b, hb⟩ := mem_ends_ofGraph.1 hm
      have h3 := h (g.symm b)
      rw [Equiv.apply_symm_apply, hb] at h3
      exact hx ⟨g.symm b, σ.injective h3⟩
    rw [h1, ((ofGraph e (D.map g)).pair_eq_self _).2 h2]

section Relabel

variable {X : TangleSkeleton} {Z : Type*}

/-- Two renamings of half-edges, one after the other, make the renaming by the product. -/
theorem IsRelabel.mul {σ τ : Equiv.Perm (HalfEdge X Z)} {A B C : JacobiDiagram X Z}
    (h₁ : IsRelabel σ A B) (h₂ : IsRelabel τ B C) : IsRelabel (τ * σ) A C := fun x => by
  rw [Equiv.Perm.mul_apply, h₂, h₁, Equiv.Perm.mul_apply]

/-- Two renamings of the same diagram differ by the renaming `τ * σ⁻¹`. -/
theorem IsRelabel.mul_inv {σ τ : Equiv.Perm (HalfEdge X Z)} {A B C : JacobiDiagram X Z}
    (h₁ : IsRelabel σ A B) (h₂ : IsRelabel τ A C) : IsRelabel (τ * σ⁻¹) B C := fun x => by
  have h := h₁ (σ⁻¹ x)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  rw [Equiv.Perm.mul_apply, h₂, Equiv.Perm.mul_apply, h, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]

/-- A renaming that fixes the two halves of an edge keeps that edge. -/
theorem IsRelabel.pair_eq_of_fixed {σ : Equiv.Perm (HalfEdge X Z)} {A B : JacobiDiagram X Z}
    (h : IsRelabel σ A B) {a b : HalfEdge X Z} (ha : σ a = a) (hb : σ b = b)
    (hab : A.pair a = b) : B.pair a = b := by
  have := h a
  rwa [ha, hab, hb] at this

open Classical in
/-- Exchanging the names of the two halves of an edge does not change a diagram. -/
theorem isRelabel_swap_self {A : JacobiDiagram X Z} {a b : HalfEdge X Z} (hab : A.pair a = b) :
    IsRelabel (Equiv.swap a b) A A := by
  have hba : A.pair b = a := by rw [← hab, A.pair_pair]
  intro x
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left, hab, Equiv.swap_apply_right, hba]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right, hba, Equiv.swap_apply_left, hab]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hxb (by rw [← A.pair_pair x, h, hab])
      · exact fun h => hxa (by rw [← A.pair_pair x, h, hba])

/-- The diagram `D` with its half-edges renamed by a bijection `σ` that permutes the half-edges
in use among themselves. -/
def relabelOn (σ : Equiv.Perm (HalfEdge X Z)) (D : JacobiDiagram X Z)
    (h₁ : ∀ x ∈ D.ends, σ x ∈ D.ends) (h₂ : ∀ x ∈ D.ends, σ.symm x ∈ D.ends) :
    JacobiDiagram X Z where
  ends := D.ends
  pair x := σ (D.pair (σ.symm x))
  pair_pair x := by simp [D.pair_pair]
  pair_eq_self x := by
    rw [← Equiv.eq_symm_apply, D.pair_eq_self]
    exact not_congr ⟨fun h => by simpa using h₁ _ h, fun h => h₂ _ h⟩
  inner_mem := D.inner_mem

/-- The renaming `σ` carries `D` to `relabelOn σ D`. -/
theorem isRelabel_relabelOn (σ : Equiv.Perm (HalfEdge X Z)) (D : JacobiDiagram X Z)
    (h₁ : ∀ x ∈ D.ends, σ x ∈ D.ends) (h₂ : ∀ x ∈ D.ends, σ.symm x ∈ D.ends) :
    IsRelabel σ D (relabelOn σ D h₁ h₂) := fun x => by simp [relabelOn]

/-- The renaming of half-edges that renames the trivalent vertices by `ν`, slot by slot, and
renumbers the legs of each label by `l`. -/
def vertexLegPerm (ν l : Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Z) where
  toFun
    | .inner v k => .inner (ν v) k
    | .leg y p => .leg y (l p)
    | .foot j t => .foot j t
  invFun
    | .inner v k => .inner (ν.symm v) k
    | .leg y p => .leg y (l.symm p)
    | .foot j t => .foot j t
  left_inv := by rintro (⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩) <;> simp
  right_inv := by rintro (⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩) <;> simp

/-- A renaming of the vertices and a renumbering of the legs is an isomorphism of diagrams. -/
theorem isIso_of_isRelabel_vertexLegPerm {ν l : Equiv.Perm ℕ} {D D' : JacobiDiagram X Z}
    (h : IsRelabel (vertexLegPerm ν l) D D') : IsIso D D' :=
  ⟨_, h, fun v => ⟨ν v, 0, fun k => by rw [add_zero]; rfl⟩, fun y p => ⟨l p, rfl⟩, fun _ t => t,
    fun _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩

/-- The slots of two distinct trivalent vertices `u` and `w`, as half-edges. -/
def slotsEmb {u w : ℕ} (huw : u ≠ w) : Fin 2 × Fin 3 ↪ HalfEdge X Z where
  toFun p := .inner (if p.1 = 0 then u else w) p.2
  inj' := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    simp only [HalfEdge.inner.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    fin_cases a <;> fin_cases b <;> simp_all

/-- A transposition, carried along an embedding, is the transposition of the images. -/
theorem viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (a b : α) :
    Equiv.Perm.viaEmbeddingHom f (Equiv.swap a b) = Equiv.swap (f a) (f b) := by
  ext x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨c, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply, f.injective.swap_apply]
  · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
      Equiv.swap_apply_of_ne_of_ne (fun h => hx ⟨a, h.symm⟩) (fun h => hx ⟨b, h.symm⟩)]

/-- Exchanging the two rows of slots is exchanging the names of the two vertices. -/
theorem viaEmbeddingHom_slotsEmb {u w : ℕ} (huw : u ≠ w) :
    Equiv.Perm.viaEmbeddingHom (slotsEmb (X := X) (Z := Z) huw)
      ((Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3))) = vertexLegPerm (Equiv.swap u w) 1 := by
  have hJ : ∀ p : Fin 2 × Fin 3, slotsEmb (X := X) (Z := Z) huw p =
      .inner (if p.1 = 0 then u else w) p.2 := fun _ => rfl
  ext x
  rcases x with ⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩
  · by_cases hu : v = u
    · subst hu
      have h0 : (HalfEdge.inner v k : HalfEdge X Z) = slotsEmb huw (0, k) := rfl
      rw [h0, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      simp [hJ, vertexLegPerm]
    · by_cases hw : v = w
      · subst hw
        have h1 : (HalfEdge.inner v k : HalfEdge X Z) = slotsEmb huw (1, k) := rfl
        rw [h1, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
        simp [hJ, vertexLegPerm]
      · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem]
        · simp [vertexLegPerm, Equiv.swap_apply_of_ne_of_ne hu hw]
        · rintro ⟨⟨a, l⟩, h⟩
          rw [hJ] at h
          simp only [HalfEdge.inner.injEq] at h
          fin_cases a <;> simp_all
  · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem]
    · rfl
    · rintro ⟨q, h⟩
      rw [hJ] at h
      cases h
  · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem]
    · rfl
    · rintro ⟨q, h⟩
      rw [hJ] at h
      cases h

end Relabel

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram HalfEdge

variable (R : Type*) [CommRing R] {Y : Type*} {m : ℕ}

/-- The class in the algebra of diagrams of a diagram without skeleton. -/
abbrev ofDiagram (D : JacobiDiagram (.twist 0) Y) : JacobiAlgebra R Y :=
  RingQuot.mkAlgHom R (AlgRel R Y) (FreeAlgebra.ι R D)

/-- Isomorphic diagrams have the same class. -/
theorem ofDiagram_eq_of_isIso {D D' : JacobiDiagram (.twist 0) Y} (h : IsIso D D') :
    ofDiagram R D = ofDiagram R D' := by
  have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := Y) (Relator.iso h))
  simpa [sub_eq_zero] using this

/-- The antisymmetry relation: exchanging the slots `1` and `2` of a trivalent vertex changes the
sign of the class. -/
theorem ofDiagram_neg_of_isAS {D D' : JacobiDiagram (.twist 0) Y} (h : IsAS D D') :
    ofDiagram R D' = -ofDiagram R D := by
  have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := Y) (Relator.as rfl h))
  simp only [map_add, Finsupp.linearCombination_single, one_smul, map_zero] at this
  exact eq_neg_of_add_eq_zero_right this

/-- The IHX relation: the classes of the three diagrams of an IHX triple add up to zero. -/
theorem ofDiagram_add_of_isIHX {D₁ D₂ D₃ : JacobiDiagram (.twist 0) Y} (h : IsIHX D₁ D₂ D₃) :
    ofDiagram R D₁ + ofDiagram R D₂ + ofDiagram R D₃ = 0 := by
  have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := Y) (Relator.ihx rfl h))
  simpa using this

/-- A transposition of three slots is the transposition of the slots `1` and `2` followed by a
rotation. -/
theorem exists_swap_eq_add {i j : Fin 3} (hij : i ≠ j) :
    ∃ c : Fin 3, ∀ k, Equiv.swap i j (Equiv.swap 1 2 k) = k + c := by
  revert i j
  decide

open Classical in
/-- Exchanging two slots of a trivalent vertex changes the sign of the class of a diagram:
the antisymmetry relation exchanges the slots `1` and `2`, and a rotation of the three slots is
an isomorphism. -/
theorem ofDiagram_neg_of_isRelabel_swap {D₁ D₂ : JacobiDiagram (.twist 0) Y} (v : ℕ)
    {i j : Fin 3} (hij : i ≠ j) (hv : .inner v 0 ∈ D₁.ends)
    (h : IsRelabel (Equiv.swap (.inner v i) (.inner v j)) D₁ D₂) :
    ofDiagram R D₂ = -ofDiagram R D₁ := by
  have hmem : ∀ k, HalfEdge.inner v k ∈ D₁.ends := fun k => D₁.inner_mem v 0 k hv
  have hinj : Function.Injective fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge (.twist 0) Y) :=
    fun _ _ h => (inner.inj h).2
  have h₁ : ∀ x ∈ D₁.ends, Equiv.swap (HalfEdge.inner v 1) (.inner v 2) x ∈ D₁.ends := by
    intro x hx
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hmem _
    · exact hmem _
    · exact hx
  have h₂ : ∀ x ∈ D₁.ends, (Equiv.swap (HalfEdge.inner v 1) (.inner v 2)).symm x ∈ D₁.ends := by
    rwa [Equiv.symm_swap]
  have hAS : IsAS D₁ (relabelOn _ D₁ h₁ h₂) := ⟨v, hv, isRelabel_relabelOn _ D₁ h₁ h₂⟩
  have hrel := (isRelabel_relabelOn _ D₁ h₁ h₂).mul_inv h
  obtain ⟨c, hc⟩ := exists_swap_eq_add hij
  have hiso : IsIso (relabelOn _ D₁ h₁ h₂) D₂ := by
    refine ⟨_, hrel, fun w => ?_, fun y p => ⟨p, ?_⟩, fun _ t => t, fun _ _ => ?_,
      fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
    · by_cases hw : w = v
      · subst hw
        refine ⟨w, c, fun k => ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.swap_inv, hinj.swap_apply 1 2 k,
          hinj.swap_apply i j, hc]
      · refine ⟨w, 0, fun k => ?_⟩
        have hne : ∀ k', (HalfEdge.inner w k : HalfEdge (.twist 0) Y) ≠ .inner v k' :=
          fun k' h => hw (inner.inj h).1
        rw [Equiv.Perm.mul_apply, Equiv.swap_inv,
          Equiv.swap_apply_of_ne_of_ne (hne 1) (hne 2),
          Equiv.swap_apply_of_ne_of_ne (hne i) (hne j), add_zero]
    · simp [Equiv.swap_apply_def]
    · simp [Equiv.swap_apply_def]
  rw [← ofDiagram_eq_of_isIso R hiso, ofDiagram_neg_of_isAS R hAS]

/-- The identity of permutations of the six slots of two trivalent vertices behind
`ofDiagram_eq_add_of_isRelabel_swap`. -/
theorem slots_perm_identity :
    (Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2) *
      ((Equiv.swap (0, 1) (0, 2) * Equiv.swap (0, 2) (1, 1)) *
        (Equiv.swap (0, 1) (0, 2) * Equiv.swap (0, 2) (1, 1)))⁻¹ *
      ((Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3)))⁻¹ : Equiv.Perm (Fin 2 × Fin 3)) =
      Equiv.swap (1, 1) (1, 2) * Equiv.swap (0, 0) (1, 0) := by
  decide

open Classical in
/-- The IHX relation in the form that exchanges partners: when an edge joins the slots `0` of
two trivalent vertices `u ≠ w`, the class of a diagram is the sum of the classes of the two
diagrams in which the slot `2` of `u` has exchanged its partner with the slot `1`, respectively
with the slot `2`, of `w`. -/
theorem ofDiagram_eq_add_of_isRelabel_swap {D D' D'' : JacobiDiagram (.twist 0) Y} {u w : ℕ}
    (huw : u ≠ w) (hp : D.pair (.inner u 0) = .inner w 0)
    (h' : IsRelabel (Equiv.swap (.inner u 2) (.inner w 1)) D D')
    (h'' : IsRelabel (Equiv.swap (.inner u 2) (.inner w 2)) D D'') :
    ofDiagram R D = ofDiagram R D' + ofDiagram R D'' := by
  have hne : (HalfEdge.inner u 0 : HalfEdge (.twist 0) Y) ≠ .inner w 0 :=
    fun h => huw (inner.inj h).1
  have hu0 : HalfEdge.inner u 0 ∈ D.ends := by
    by_contra h
    exact hne (((D.pair_eq_self _).2 h).symm.trans hp)
  have hw0 : HalfEdge.inner w 0 ∈ D.ends := by
    by_contra h
    have h1 := (D.pair_eq_self _).2 h
    rw [← hp, D.pair_pair] at h1
    exact hne (h1.trans hp)
  have hu : ∀ k, HalfEdge.inner u k ∈ D.ends := fun k => D.inner_mem u 0 k hu0
  have hw : ∀ k, HalfEdge.inner w k ∈ D.ends := fun k => D.inner_mem w 0 k hw0
  have hswap : ∀ {a b : HalfEdge (.twist 0) Y}, a ∈ D.ends → b ∈ D.ends → ∀ x ∈ D.ends,
      Equiv.swap a b x ∈ D.ends := by
    intro a b ha hb x hx
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hb
    · exact ha
    · exact hx
  -- the three diagrams of the IHX relation of `JacobiDiagram.IsIHX`
  set ρ : Equiv.Perm (HalfEdge (.twist 0) Y) :=
    Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1) with hρ
  have hρinv :
      ρ⁻¹ = Equiv.swap (.inner u 2) (.inner w 1) * Equiv.swap (.inner u 1) (.inner u 2) := by
    rw [hρ, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  have h₁ : ∀ x ∈ D.ends, ρ x ∈ D.ends := fun x hx =>
    hswap (hu 1) (hu 2) _ (hswap (hu 2) (hw 1) x hx)
  have h₂ : ∀ x ∈ D.ends, ρ.symm x ∈ D.ends := fun x hx => by
    change ρ⁻¹ x ∈ D.ends
    rw [hρinv]
    exact hswap (hu 2) (hw 1) _ (hswap (hu 1) (hu 2) x hx)
  have r₂ := isRelabel_relabelOn ρ D h₁ h₂
  have r₃ := isRelabel_relabelOn ρ (relabelOn ρ D h₁ h₂) h₁ h₂
  have hihx := ofDiagram_add_of_isIHX R (show IsIHX D _ _ from ⟨u, w, huw, hp, r₂, r₃⟩)
  -- the second diagram is `D'` with the orientation of `u` reversed
  have e₂ : ofDiagram R D' = -ofDiagram R (relabelOn ρ D h₁ h₂) := by
    refine ofDiagram_neg_of_isRelabel_swap R u (i := 1) (j := 2) (by decide) hu0 ?_
    have := r₂.mul_inv h'
    rwa [hρinv, ← mul_assoc, Equiv.swap_mul_self, one_mul] at this
  -- the third diagram, with `u` and `w` exchanged, is `D''` with the orientation of `w` reversed
  have hε₁ : ∀ x ∈ D.ends, vertexLegPerm (Equiv.swap u w) 1 x ∈ D.ends := by
    rintro (⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩) hx
    · change HalfEdge.inner (Equiv.swap u w v) k ∈ D.ends
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact hw k
      · exact hu k
      · exact hx
    · exact hx
    · exact hx
  have r₄ := isRelabel_relabelOn (vertexLegPerm (Equiv.swap u w) 1)
    (relabelOn ρ (relabelOn ρ D h₁ h₂) h₁ h₂) hε₁ hε₁
  have hiso := isIso_of_isRelabel_vertexLegPerm r₄
  have e₃ : ofDiagram R D'' = -ofDiagram R (relabelOn ρ (relabelOn ρ D h₁ h₂) h₁ h₂) := by
    rw [ofDiagram_eq_of_isIso R hiso]
    refine ofDiagram_neg_of_isRelabel_swap R w (i := 1) (j := 2) (by decide) hw0 ?_
    have q₂ := r₄.mul_inv ((r₂.mul r₃).mul_inv h'')
    have key := congrArg (Equiv.Perm.viaEmbeddingHom (slotsEmb (X := .twist 0) (Z := Y) huw))
      slots_perm_identity
    simp only [map_mul, map_inv, viaEmbeddingHom_swap, viaEmbeddingHom_slotsEmb] at key
    have key' : Equiv.swap (HalfEdge.inner u 2) (.inner w 2) * (ρ * ρ)⁻¹ *
        (vertexLegPerm (Equiv.swap u w) 1)⁻¹ = Equiv.swap (HalfEdge.inner w 1) (.inner w 2) *
          Equiv.swap (HalfEdge.inner u 0 : HalfEdge (.twist 0) Y) (.inner w 0) := key
    rw [key'] at q₂
    have hfix : ∀ a : HalfEdge (.twist 0) Y, a ≠ .inner u 1 → a ≠ .inner u 2 → a ≠ .inner w 1 →
        ρ a = a := fun a h1 h2 h3 => by
      rw [hρ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hu0' : ρ (.inner u 0) = .inner u 0 :=
      hfix _ (by simp) (by simp) (by simp)
    have hw0' : ρ (.inner w 0) = .inner w 0 :=
      hfix _ (by simp) (by simp) (by simp)
    have p₃ := r₃.pair_eq_of_fixed hu0' hw0' (r₂.pair_eq_of_fixed hu0' hw0' hp)
    have p₄ : (relabelOn (vertexLegPerm (Equiv.swap u w) 1)
        (relabelOn ρ (relabelOn ρ D h₁ h₂) h₁ h₂) hε₁ hε₁).pair (.inner w 0) = .inner u 0 := by
      have := r₄ (.inner u 0)
      rw [p₃] at this
      simpa [vertexLegPerm] using this
    have q₃ := (isRelabel_swap_self p₄).mul_inv q₂
    rwa [Equiv.swap_comm (HalfEdge.inner w 0), mul_inv_cancel_right] at q₃
  rw [e₂, e₃]
  linear_combination (exp := 1) hihx

open Classical in
/-- The linear map from the space of uni-trivalent graphs with the legs `0, …, m - 1`, taken
modulo AS and IHX, to the algebra of Jacobi diagrams without skeleton, that gives the leg `l`
the label `e l`: the class of a graph goes to the class of the same graph. -/
def ofGraphSpace (e : Fin m → Y) : Jacobi.Space R (Fin m) →ₗ[R] JacobiAlgebra R Y :=
  Jacobi.Space.lift (fun _ D => ofDiagram R (ofGraph e D))
    (fun n D π => by
      refine (ofDiagram_eq_of_isIso R (isIso_of_isRelabel_vertexLegPerm
        (ν := π.viaFintypeEmbedding Fin.valEmbedding) (l := 1)
        (isRelabel_ofGraph_map D (Jacobi.Diagram.vertexEquiv (Fin m) π) _ ?_))).symm
      rintro (⟨v, i⟩ | l)
      · change HalfEdge.inner (π.viaFintypeEmbedding Fin.valEmbedding (Fin.valEmbedding v)) i = _
        rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
        rfl
      · rfl)
    (fun n D v i j hij => by
      refine ofDiagram_neg_of_isRelabel_swap R v hij
        (mem_ends_ofGraph.2 ⟨Sum.inl (v, 0), rfl⟩) ?_
      exact isRelabel_ofGraph_map D _ _ fun a =>
        (ofGraphHalfEdge n e).injective.swap_apply (Sum.inl (v, i)) (Sum.inl (v, j)) a)
    (fun n D v w hvw h => by
      refine ofDiagram_eq_add_of_isRelabel_swap R (u := v) (w := w)
        (fun h' => hvw (Fin.ext h')) ?_ ?_ ?_
      · rw [← ofGraphHalfEdge_inl e v 0, ofGraph_pair_apply, h]
        rfl
      · exact isRelabel_ofGraph_map D _ _ fun a =>
          (ofGraphHalfEdge n e).injective.swap_apply (Sum.inl (v, 2)) (Sum.inl (w, 1)) a
      · exact isRelabel_ofGraph_map D _ _ fun a =>
          (ofGraphHalfEdge n e).injective.swap_apply (Sum.inl (v, 2)) (Sum.inl (w, 2)) a)

/-- The class of a graph goes to the class of its Jacobi diagram. -/
theorem ofGraphSpace_of (e : Fin m → Y) (n : ℕ) (D : Jacobi.Diagram (Fin n) (Fin m)) :
    ofGraphSpace R e (Jacobi.Space.of R n D) = ofDiagram R (ofGraph e D) :=
  Jacobi.Space.lift_of _ _ _ _ n D

/-- Renaming the legs of the graphs by a permutation `s` and then labelling the leg `l` by `e l`
is labelling the leg `l` by `e (s l)`. -/
theorem ofGraphSpace_relabelLegs (e : Fin m → Y) (s : Equiv.Perm (Fin m))
    (x : Jacobi.Space R (Fin m)) :
    ofGraphSpace R e (Jacobi.Space.relabelLegs R s x) = ofGraphSpace R (e ∘ s) x := by
  suffices h : (ofGraphSpace R e).comp (Jacobi.Space.relabelLegs R s) = ofGraphSpace R (e ∘ s) from
    LinearMap.congr_fun h x
  refine Jacobi.Space.hom_ext fun n D => ?_
  rw [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, ofGraphSpace_of, ofGraphSpace_of]
  refine (ofDiagram_eq_of_isIso R (isIso_of_isRelabel_vertexLegPerm (ν := 1)
    (l := s.viaFintypeEmbedding Fin.valEmbedding)
    (isRelabel_ofGraph_map D (Jacobi.Diagram.legEquiv (Fin n) s) _ ?_))).symm
  rintro (⟨v, i⟩ | l)
  · rfl
  · change HalfEdge.leg (e (s l)) (s.viaFintypeEmbedding Fin.valEmbedding (Fin.valEmbedding l)) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    rfl

/-- The image of the element `T_{k+2}` of Le, Murakami and Ohtsuki with the labels
`e 1, …, e (k + 1), e 0` on its legs is its image with the labels `e 0, …, e (k + 1)`: it does not
depend on the leg at which the cyclic order of the legs starts (their Proposition 2.6). -/
theorem ofGraphSpace_tree_comp_finRotate [Algebra ℚ R] (k : ℕ) (e : Fin (k + 2) → Y) :
    ofGraphSpace R (e ∘ ⇑(finRotate (k + 2))) (LMO.tree R k) = ofGraphSpace R e (LMO.tree R k) := by
  rw [← ofGraphSpace_relabelLegs, LMO.relabelLegs_finRotate_tree]

end JacobiAlgebra
