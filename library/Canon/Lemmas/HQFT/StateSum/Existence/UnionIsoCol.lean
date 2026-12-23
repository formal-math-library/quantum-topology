/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.UnionIso

/-!
# The colourings under the isomorphisms of unions

Under the pairs of colourings of the pieces, the bijection of colourings of a union of
isomorphisms is the product of theirs, exchanging the pieces exchanges the pair, changing the
brackets changes the brackets, and an empty piece is dropped.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L P : XManifold.{u} X x 2}
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}

/-- The number at an edge of the image of a colouring is the number at its preimage. -/
theorem Mark.Iso.colEquiv_edge_of_eq {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') (c : m.Col φ R)
    {e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {e' : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge} (h₁ : i.e e.1.1 = e'.1.1)
    (h₂ : i.e e.1.2 = e'.1.2) : ((i.colEquiv φ R c).1 e' : ℕ) = c.1 e := by
  rw [Mark.Iso.colEquiv_edge]
  exact Mark.col_edge_congr c (Prod.ext (i.e.symm_apply_eq.2 h₁.symm)
    (i.e.symm_apply_eq.2 h₂.symm))

/-- The number at a triangle of the image of a colouring is the number at its preimage. -/
theorem Mark.Iso.colEquiv_state_of_eq {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') (c : m.Col φ R)
    {t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {t' : m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle} (h₁ : i.e t.1.1 = t'.1.1)
    (h₂ : i.e t.1.2.1 = t'.1.2.1) (h₃ : i.e t.1.2.2 = t'.1.2.2) :
    ((i.colEquiv φ R c).2 t' : ℕ) = c.2 t := by
  rw [Mark.Iso.colEquiv_state]
  exact Mark.col_triangle_congr c (Prod.ext (i.e.symm_apply_eq.2 h₁.symm)
    (Prod.ext (i.e.symm_apply_eq.2 h₂.symm) (i.e.symm_apply_eq.2 h₃.symm)))

/-- The colourings under an isomorphism restrict as the colourings under its restriction. -/
theorem Mark.Iso.restrictCol_colEquiv {M₀ N₀ : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {f₀ : M₀.XHomeomorph N₀} {m : Mark x M} {m' : Mark x N} {m₀ : Mark x M₀} {m₀' : Mark x N₀}
    (i : Mark.Iso f m m') (j : Mark.Iso f₀ m₀ m₀')
    {ι : Fin m₀.T.numVertices → Fin m.T.numVertices}
    {ι' : Fin m₀'.T.numVertices → Fin m'.T.numVertices}
    (hι : IsOrdEmbedding ι m₀.T.complex.toPreAbstractSimplicialComplex
      m.T.complex.toPreAbstractSimplicialComplex)
    (hdeg : ∀ e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m.deg φ (ι e.1.1) (ι e.1.2) = m₀.deg φ e.1.1 e.1.2)
    (hι' : IsOrdEmbedding ι' m₀'.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hdeg' : ∀ e : m₀'.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m'.deg φ (ι' e.1.1) (ι' e.1.2) = m₀'.deg φ e.1.1 e.1.2)
    (h : ∀ v, i.e (ι v) = ι' (j.e v)) (c : m.Col φ R) :
    Mark.restrictCol hι' hdeg' (i.colEquiv φ R c) =
      j.colEquiv φ R (Mark.restrictCol hι hdeg c) := by
  have h' : ∀ v, i.e (ι (j.e.symm v)) = ι' v := fun v => by rw [h, Equiv.apply_symm_apply]
  refine Mark.col_ext (fun e => ?_) fun t => ?_
  · refine (Mark.restrictCol_edge hι' hdeg' _ e).trans ((i.colEquiv_edge_of_eq c
      (e := OrdEdge.push hι (OrdEdge.push j.symm.isOrdEmbedding e)) (e' := OrdEdge.push hι' e)
      (h' _) (h' _)).trans ?_)
    exact (Mark.restrictCol_edge hι hdeg c _).symm.trans (j.colEquiv_edge _ e).symm
  · refine (Mark.restrictCol_triangle hι' hdeg' _ t).trans ((i.colEquiv_state_of_eq c
      (t := OrdTriangle.push hι (OrdTriangle.push j.symm.isOrdEmbedding t))
      (t' := OrdTriangle.push hι' t) (h' _) (h' _)
      (h' _)).trans ?_)
    exact (Mark.restrictCol_triangle hι hdeg c _).symm.trans (j.colEquiv_state _ t).symm

/-- An isomorphism that is the identity on a part keeps the restrictions to it. -/
theorem Mark.Iso.restrictCol_colEquiv_self {M₀ : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} {m₀ : Mark x M₀} (i : Mark.Iso f m m')
    {ι : Fin m₀.T.numVertices → Fin m.T.numVertices}
    {ι' : Fin m₀.T.numVertices → Fin m'.T.numVertices}
    (hι : IsOrdEmbedding ι m₀.T.complex.toPreAbstractSimplicialComplex
      m.T.complex.toPreAbstractSimplicialComplex)
    (hdeg : ∀ e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m.deg φ (ι e.1.1) (ι e.1.2) = m₀.deg φ e.1.1 e.1.2)
    (hι' : IsOrdEmbedding ι' m₀.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hdeg' : ∀ e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m'.deg φ (ι' e.1.1) (ι' e.1.2) = m₀.deg φ e.1.1 e.1.2)
    (h : ∀ v, i.e (ι v) = ι' v) (c : m.Col φ R) :
    Mark.restrictCol hι' hdeg' (i.colEquiv φ R c) = Mark.restrictCol hι hdeg c := by
  rw [i.restrictCol_colEquiv (Mark.Iso.refl m₀) hι hdeg hι' hdeg' h, Mark.Iso.colEquiv_refl,
    Equiv.refl_apply]

/-- Restricting twice is restricting along the composite. -/
theorem Mark.restrictCol_restrictCol {m : Mark x M} {m' : Mark x N} {m'' : Mark x L}
    {ι : Fin m.T.numVertices → Fin m'.T.numVertices}
    {ι' : Fin m'.T.numVertices → Fin m''.T.numVertices}
    (hι : IsOrdEmbedding ι m.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hdeg : ∀ e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m'.deg φ (ι e.1.1) (ι e.1.2) = m.deg φ e.1.1 e.1.2)
    (hι' : IsOrdEmbedding ι' m'.T.complex.toPreAbstractSimplicialComplex
      m''.T.complex.toPreAbstractSimplicialComplex)
    (hdeg' : ∀ e : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m''.deg φ (ι' e.1.1) (ι' e.1.2) = m'.deg φ e.1.1 e.1.2) (c : m''.Col φ R) :
    Mark.restrictCol hι hdeg (Mark.restrictCol hι' hdeg' c) =
      Mark.restrictCol (hι.trans hι')
        (fun e => (hdeg' (OrdEdge.push hι e)).trans (hdeg e)) c :=
  Mark.col_ext (fun _ => rfl) fun _ => rfl

/-- A union of isomorphisms acts on the pairs of colourings by the two bijections. -/
theorem Mark.Iso.unionColEquiv_union {M' N' L' : XManifold.{u} X x 2}
    {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'} {f : M.XHomeomorph M'}
    {g : N.XHomeomorph N'} (h : L.XHomeomorph L')
    (hi : ∀ p, h.toDiffeomorph (D.i p) = D'.i (f.toDiffeomorph p))
    (hj : ∀ p, h.toDiffeomorph (D.j p) = D'.j (g.toDiffeomorph p)) {a : Mark x M} {b : Mark x N}
    {a' : Mark x M'} {b' : Mark x N'} (i : Mark.Iso f a a') (j : Mark.Iso g b b')
    (c : (a.union D b).Col φ R) :
    a'.unionColEquiv D' b' φ R ((i.union h hi hj j).colEquiv φ R c) =
      (i.colEquiv φ R (a.unionFst D b φ R c), j.colEquiv φ R (a.unionSnd D b φ R c)) :=
  Prod.ext
    ((i.union h hi hj j).restrictCol_colEquiv i (a.isOrdEmbedding_unionInl D b) _
      (a'.isOrdEmbedding_unionInl D' b') _ (Mark.unionCongrEquiv_inl D D' i.e j.e) c)
    ((i.union h hi hj j).restrictCol_colEquiv j (a.isOrdEmbedding_unionInr D b) _
      (a'.isOrdEmbedding_unionInr D' b') _ (Mark.unionCongrEquiv_inr D D' i.e j.e) c)

/-- Exchanging the pieces exchanges the pair of colourings. -/
theorem Mark.unionColEquiv_unionSwap (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L)
    (a : Mark x M) (b : Mark x N) (hi : ∀ q, D'.i q = D.j q) (hj : ∀ p, D'.j p = D.i p)
    (c : (a.union D b).Col φ R) :
    b.unionColEquiv D' a φ R ((Mark.unionSwap D D' a b hi hj).colEquiv φ R c) =
      (a.unionColEquiv D b φ R c).swap := by
  have h₁ := (Mark.unionSwap D D' a b hi hj).restrictCol_colEquiv (Mark.Iso.refl b)
    (a.isOrdEmbedding_unionInr D b) (fun e => a.union_deg_inr D b φ _ _ e.2.2)
    (b.isOrdEmbedding_unionInl D' a) (fun e => b.union_deg_inl D' a φ _ _ e.2.2)
    (Mark.swapEquiv_inr D D' a b) c
  have h₂ := (Mark.unionSwap D D' a b hi hj).restrictCol_colEquiv (Mark.Iso.refl a)
    (a.isOrdEmbedding_unionInl D b) (fun e => a.union_deg_inl D b φ _ _ e.2.2)
    (b.isOrdEmbedding_unionInr D' a) (fun e => b.union_deg_inr D' a φ _ _ e.2.2)
    (Mark.swapEquiv_inl D D' a b) c
  rw [Mark.Iso.colEquiv_refl, Equiv.refl_apply] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- Dropping an empty piece keeps the first colouring. -/
theorem Mark.unionFst_unionEmpty (D : M.DisjointUnion N L) [IsEmpty N.M] (f : M.XHomeomorph L)
    (hf : ∀ p, f.toDiffeomorph p = D.i p) (a : Mark x M) (b : Mark x N) (c : a.Col φ R) :
    a.unionFst D b φ R ((Mark.unionEmpty D f hf a b).colEquiv φ R c) = c :=
  Mark.col_ext (fun _ => (Mark.unionEmpty D f hf a b).colEquiv_edge_of_eq c rfl rfl)
    fun _ => (Mark.unionEmpty D f hf a b).colEquiv_state_of_eq c rfl rfl rfl

/-- Changing the brackets changes the brackets of the triple of colourings. -/
theorem Mark.unionColEquiv_unionAssoc {Q R' : XManifold.{u} X x 2}
    (D₁ : M.DisjointUnion N Q) (D₂ : Q.DisjointUnion P L) (E₁ : N.DisjointUnion P R')
    (E₂ : M.DisjointUnion R' L) (h₁ : ∀ p, D₂.i (D₁.i p) = E₂.i p)
    (h₂ : ∀ p, D₂.i (D₁.j p) = E₂.j (E₁.i p)) (h₃ : ∀ p, D₂.j p = E₂.j (E₁.j p))
    (a : Mark x M) (b : Mark x N) (c : Mark x P)
    (q : ((a.union D₁ b).union D₂ c).Col φ R) :
    let q' := (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c).colEquiv φ R q
    a.unionFst E₂ (b.union E₁ c) φ R q' =
        a.unionFst D₁ b φ R ((a.union D₁ b).unionFst D₂ c φ R q) ∧
      b.unionFst E₁ c φ R (a.unionSnd E₂ (b.union E₁ c) φ R q') =
        a.unionSnd D₁ b φ R ((a.union D₁ b).unionFst D₂ c φ R q) ∧
      b.unionSnd E₁ c φ R (a.unionSnd E₂ (b.union E₁ c) φ R q') =
        (a.union D₁ b).unionSnd D₂ c φ R q := by
  intro q'
  refine ⟨?_, ?_, ?_⟩
  · exact ((Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c).restrictCol_colEquiv_self
      ((a.isOrdEmbedding_unionInl D₁ b).trans ((a.union D₁ b).isOrdEmbedding_unionInl D₂ c)) _
      (a.isOrdEmbedding_unionInl E₂ (b.union E₁ c)) _
      (Mark.assocEquiv_first D₁ D₂ E₁ E₂ a b c) q).trans
      (Mark.restrictCol_restrictCol _ _ _ _ q).symm
  · exact (Mark.restrictCol_restrictCol _ _ _ _ q').trans
      (((Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c).restrictCol_colEquiv_self
      ((a.isOrdEmbedding_unionInr D₁ b).trans ((a.union D₁ b).isOrdEmbedding_unionInl D₂ c)) _
      ((b.isOrdEmbedding_unionInl E₁ c).trans (a.isOrdEmbedding_unionInr E₂ (b.union E₁ c))) _
      (Mark.assocEquiv_second D₁ D₂ E₁ E₂ a b c) q).trans
      (Mark.restrictCol_restrictCol _ _ _ _ q).symm)
  · exact (Mark.restrictCol_restrictCol _ _ _ _ q').trans
      ((Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c).restrictCol_colEquiv_self
      ((a.union D₁ b).isOrdEmbedding_unionInr D₂ c) _
      ((b.isOrdEmbedding_unionInr E₁ c).trans (a.isOrdEmbedding_unionInr E₂ (b.union E₁ c))) _
      (Mark.assocEquiv_third D₁ D₂ E₁ E₂ a b c) q)

end HQFT.StateSum

end
