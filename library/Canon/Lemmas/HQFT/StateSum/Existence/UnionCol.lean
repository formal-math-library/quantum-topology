/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.Union

/-!
# The colourings of the mark of a disjoint union

The colourings of a union of marks are the pairs of colourings of the marks, by restriction along
the two inclusions.

## Main definitions

* `HQFT.StateSum.Mark.unionColEquiv`: the colourings of a union as pairs of colourings.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

/-- Values on the two parts of a set give a function on it. -/
theorem exists_pi_of_bijective_sumElim {α β δ : Type*} {P : δ → Sort*} {f : α → δ} {g : β → δ}
    (hfg : Function.Bijective (Sum.elim f g)) (p : ∀ a, P (f a)) (q : ∀ b, P (g b)) :
    ∃ s : ∀ c, P c, (∀ a, s (f a) = p a) ∧ ∀ b, s (g b) = q b :=
  ⟨Equiv.piCongrLeft P (Equiv.ofBijective _ hfg) fun c => Sum.rec (motive := fun _ => P _) p q c,
    fun a => Equiv.piCongrLeft_apply_apply P (Equiv.ofBijective _ hfg) _ (Sum.inl a),
    fun b => Equiv.piCongrLeft_apply_apply P (Equiv.ofBijective _ hfg) _ (Sum.inr b)⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{u} X x 2}
  (D : M.DisjointUnion N L) (m : Mark x M) (m' : Mark x N)

/-- The first piece is embedded in the union with its order. -/
theorem Mark.isOrdEmbedding_unionInl : IsOrdEmbedding (m.unionInl D m')
    m.T.complex.toPreAbstractSimplicialComplex
    (m.union D m').T.complex.toPreAbstractSimplicialComplex :=
  ⟨(m.strictMono_unionInl D m').injective, fun _ _ h _ => m.strictMono_unionInl D m' h,
    fun _ hs => m.image_unionInl_mem D m' hs⟩

/-- The second piece is embedded in the union with its order. -/
theorem Mark.isOrdEmbedding_unionInr : IsOrdEmbedding (m.unionInr D m')
    m'.T.complex.toPreAbstractSimplicialComplex
    (m.union D m').T.complex.toPreAbstractSimplicialComplex :=
  ⟨(m.strictMono_unionInr D m').injective, fun _ _ h _ => m.strictMono_unionInr D m' h,
    fun _ hs => m.image_unionInr_mem D m' hs⟩

/-- The edges of a union are those of the pieces. -/
theorem Mark.bijective_unionEdge :
    Function.Bijective (Sum.elim (OrdEdge.push (m.isOrdEmbedding_unionInl D m'))
      (OrdEdge.push (m.isOrdEmbedding_unionInr D m'))) := by
  refine ⟨(OrdEdge.push_injective _).sumElim (OrdEdge.push_injective _)
    fun a b h => m.unionInl_ne_unionInr D m' _ _ (congrArg (fun e => e.1.1) h), fun e => ?_⟩
  rcases (m.mem_union_faces D m').1 e.2.2 with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
  · obtain ⟨e', he'⟩ := (m.isOrdEmbedding_unionInl D m').exists_push_edge e ht hts
    exact ⟨Sum.inl e', he'⟩
  · obtain ⟨e', he'⟩ := (m.isOrdEmbedding_unionInr D m').exists_push_edge e ht hts
    exact ⟨Sum.inr e', he'⟩

/-- The triangles of a union are those of the pieces. -/
theorem Mark.bijective_unionTriangle :
    Function.Bijective (Sum.elim (OrdTriangle.push (m.isOrdEmbedding_unionInl D m'))
      (OrdTriangle.push (m.isOrdEmbedding_unionInr D m'))) := by
  refine ⟨(OrdTriangle.push_injective _).sumElim (OrdTriangle.push_injective _)
    fun a b h => m.unionInl_ne_unionInr D m' _ _ (congrArg (fun e => e.1.1) h), fun e => ?_⟩
  rcases (m.mem_union_faces D m').1 e.2.2.2 with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
  · obtain ⟨e', he'⟩ := (m.isOrdEmbedding_unionInl D m').exists_push_triangle e ht hts
    exact ⟨Sum.inl e', he'⟩
  · obtain ⟨e', he'⟩ := (m.isOrdEmbedding_unionInr D m').exists_push_triangle e ht hts
    exact ⟨Sum.inr e', he'⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- The colouring of the first piece in a colouring of the union. -/
def Mark.unionFst (c : (m.union D m').Col φ R) : m.Col φ R :=
  Mark.restrictCol (m.isOrdEmbedding_unionInl D m')
    (fun e => m.union_deg_inl D m' φ _ _ e.2.2) c

/-- The colouring of the second piece in a colouring of the union. -/
def Mark.unionSnd (c : (m.union D m').Col φ R) : m'.Col φ R :=
  Mark.restrictCol (m.isOrdEmbedding_unionInr D m')
    (fun e => m.union_deg_inr D m' φ _ _ e.2.2) c

/-- A colouring of a union is a pair of colourings of the pieces. -/
theorem Mark.bijective_unionCol :
    Function.Bijective fun c => (m.unionFst D m' φ R c, m.unionSnd D m' φ R c) := by
  refine ⟨fun c c' h => ?_, fun ⟨a, b⟩ => ?_⟩
  · have h₁ : m.unionFst D m' φ R c = m.unionFst D m' φ R c' := congrArg Prod.fst h
    have h₂ : m.unionSnd D m' φ R c = m.unionSnd D m' φ R c' := congrArg Prod.snd h
    refine Mark.col_ext (fun e => ?_) fun t => ?_
    · obtain ⟨e | e, rfl⟩ := (m.bijective_unionEdge D m').2 e
      · exact congrArg (fun p : m.Col φ R => (p.1 e).val) h₁
      · exact congrArg (fun p : m'.Col φ R => (p.1 e).val) h₂
    · obtain ⟨t | t, rfl⟩ := (m.bijective_unionTriangle D m').2 t
      · exact congrArg (fun p : m.Col φ R => (p.2 t).val) h₁
      · exact congrArg (fun p : m'.Col φ R => (p.2 t).val) h₂
  obtain ⟨ℓ, hℓa, hℓb⟩ := exists_pi_of_bijective_sumElim
    (P := fun e => Fin (R.n ((m.union D m').deg φ e.1.1 e.1.2))) (m.bijective_unionEdge D m')
    (fun e => Fin.cast (congrArg R.n (m.union_deg_inl D m' φ _ _ e.2.2).symm) (a.1 e))
    fun e => Fin.cast (congrArg R.n (m.union_deg_inr D m' φ _ _ e.2.2).symm) (b.1 e)
  have hl : ∀ e, (m.union D m').label φ R ℓ
      (OrdEdge.push (m.isOrdEmbedding_unionInl D m') e) = m.label φ R a.1 e :=
    fun e => by
      refine (congrArg (fun i => (⟨_, i⟩ : R.Label)) (hℓa e)).trans ?_
      exact Mark.label_cast (m.union_deg_inl D m' φ _ _ e.2.2).symm _
  have hr : ∀ e, (m.union D m').label φ R ℓ
      (OrdEdge.push (m.isOrdEmbedding_unionInr D m') e) = m'.label φ R b.1 e :=
    fun e => by
      refine (congrArg (fun i => (⟨_, i⟩ : R.Label)) (hℓb e)).trans ?_
      exact Mark.label_cast (m.union_deg_inr D m' φ _ _ e.2.2).symm _
  obtain ⟨σ, hσa, hσb⟩ := exists_pi_of_bijective_sumElim
    (P := fun t : (m.union D m').T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      Fin (R.rank ((m.union D m').label φ R ℓ t.edge0) ((m.union D m').label φ R ℓ t.edge1)
        ((m.union D m').label φ R ℓ t.edge2))) (m.bijective_unionTriangle D m')
    (fun t => Fin.cast (by rw [← hl t.edge0, ← hl t.edge1, ← hl t.edge2]; rfl) (a.2 t))
    fun t => Fin.cast (by rw [← hr t.edge0, ← hr t.edge1, ← hr t.edge2]; rfl) (b.2 t)
  refine ⟨⟨ℓ, σ⟩, Prod.ext (Mark.col_ext (fun e => ?_) fun t => ?_)
    (Mark.col_ext (fun e => ?_) fun t => ?_)⟩
  · exact (congrArg Fin.val (hℓa e) :)
  · exact (congrArg Fin.val (hσa t) :)
  · exact (congrArg Fin.val (hℓb e) :)
  · exact (congrArg Fin.val (hσb t) :)

/-- The colourings of a union of marks are the pairs of colourings. -/
def Mark.unionColEquiv : (m.union D m').Col φ R ≃ m.Col φ R × m'.Col φ R :=
  Equiv.ofBijective _ (m.bijective_unionCol D m' φ R)

/-- The pair of colourings of a colouring of a union consists of the two restrictions. -/
@[simp]
theorem Mark.unionColEquiv_apply (c : (m.union D m').Col φ R) :
    m.unionColEquiv D m' φ R c = (m.unionFst D m' φ R c, m.unionSnd D m' φ R c) :=
  rfl

end HQFT.StateSum

end
