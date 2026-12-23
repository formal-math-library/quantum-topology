/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The value of a filling of a disjoint union

A filling is a part of another if its triangulation embeds with the orders, signs and degrees,
the bases going to the bases (`HQFT.StateSum.Filling.IsPart`).  If a filling consists of two
disjoint parts, its value is the product of their values at the restricted colourings
(`HQFT.StateSum.Filling.value_eq_mul`); between marks of disjoint unions it is their Kronecker
product (`HQFT.StateSum.Filling.value_union`).
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ)

namespace Filling

variable {W₁ W₂ W : XCobordism.{u} X x 2} {m₀ : Mark x W₁.xBase₀} {m₁ : Mark x W₁.xBase₁}
  {n₀ : Mark x W₂.xBase₀} {n₁ : Mark x W₂.xBase₁} {p₀ : Mark x W.xBase₀}
  {p₁ : Mark x W.xBase₁}

/-- The filling `E` is a part of `F` along the map `f` of the vertices: it keeps orders, signs
and degrees, its bases are embedded in those of `F`, and a face of a base of `F` that lies in
the part is a face of its base. -/
structure IsPart (E : Filling W₁ m₀ m₁) (F : Filling W p₀ p₁)
    (f : Fin E.T.numVertices → Fin F.T.numVertices)
    (a₀ : Fin m₀.T.numVertices → Fin p₀.T.numVertices)
    (a₁ : Fin m₁.T.numVertices → Fin p₁.T.numVertices) : Prop where
  emb : IsOrdEmbedding f E.T.complex.toPreAbstractSimplicialComplex
    F.T.complex.toPreAbstractSimplicialComplex
  emb₀ : IsOrdEmbedding a₀ m₀.T.complex.toPreAbstractSimplicialComplex
    p₀.T.complex.toPreAbstractSimplicialComplex
  emb₁ : IsOrdEmbedding a₁ m₁.T.complex.toPreAbstractSimplicialComplex
    p₁.T.complex.toPreAbstractSimplicialComplex
  comm₀ : ∀ v, F.ι₀ (a₀ v) = f (E.ι₀ v)
  comm₁ : ∀ v, F.ι₁ (a₁ v) = f (E.ι₁ v)
  exists_mem₀ : ∀ s ∈ p₀.T.faces, ∀ t ∈ E.T.faces, s.image F.ι₀ = t.image f →
    ∃ u ∈ m₀.T.faces, u.image a₀ = s
  exists_mem₁ : ∀ s ∈ p₁.T.faces, ∀ t ∈ E.T.faces, s.image F.ι₁ = t.image f →
    ∃ u ∈ m₁.T.faces, u.image a₁ = s
  deg : ∀ u v, {u, v} ∈ E.T.faces → F.deg φ (f u) (f v) = E.deg φ u v
  sign : ∀ (s : E.T.Simplex 3) (s' : F.T.Simplex 3), s'.1 = s.1.image f → F.sign s' = E.sign s

namespace IsPart

variable {E : Filling W₁ m₀ m₁} {F : Filling W p₀ p₁}
  {f : Fin E.T.numVertices → Fin F.T.numVertices}
  {a₀ : Fin m₀.T.numVertices → Fin p₀.T.numVertices}
  {a₁ : Fin m₁.T.numVertices → Fin p₁.T.numVertices} (h : IsPart φ E F f a₀ a₁)

include h

theorem deg₀ (e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    p₀.deg φ (a₀ e.1.1) (a₀ e.1.2) = m₀.deg φ e.1.1 e.1.2 := by
  have huv := e.2.2
  rw [← F.deg_ι₀ φ (by simpa [Finset.image_insert] using h.emb₀.mem _ huv), h.comm₀, h.comm₀,
    h.deg _ _ (by simpa [Finset.image_insert] using E.mem₀ _ huv), E.deg_ι₀ φ huv]

theorem deg₁ (e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    p₁.deg φ (a₁ e.1.1) (a₁ e.1.2) = m₁.deg φ e.1.1 e.1.2 := by
  have huv := e.2.2
  rw [← F.deg_ι₁ φ (by simpa [Finset.image_insert] using h.emb₁.mem _ huv), h.comm₁, h.comm₁,
    h.deg _ _ (by simpa [Finset.image_insert] using E.mem₁ _ huv), E.deg_ι₁ φ huv]

variable (d₀ : p₀.Col φ R) (d₁ : p₁.Col φ R)

/-- The weights of the labels on a part are those of the whole, the colourings restricted. -/
theorem edgeWeight_eq (e : E.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    E.edgeWeight φ R (Mark.restrictCol h.emb₀ h.deg₀ d₀)
        (Mark.restrictCol h.emb₁ h.deg₁ d₁) e.1.1 e.1.2 =
      F.edgeWeight φ R d₀ d₁ (f e.1.1) (f e.1.2) := by
  classical
  funext j
  by_cases he₀ : e ∈ Set.range (OrdEdge.push E.isOrdEmbedding₀)
  · obtain ⟨a, rfl⟩ := he₀
    refine (E.edgeWeight_ι₀ φ R _ _ a j).trans ?_
    change _ = F.edgeWeight φ R d₀ d₁ (f (E.ι₀ a.1.1)) (f (E.ι₀ a.1.2)) j
    rw [← h.comm₀, ← h.comm₀]
    refine Eq.trans ?_ (F.edgeWeight_ι₀ φ R d₀ d₁ (a.push h.emb₀) j).symm
    exact congrArg (fun l => if j = l then (1 : k) else 0)
      (Mark.restrictCol_label h.emb₀ h.deg₀ d₀ a)
  by_cases he₁ : e ∈ Set.range (OrdEdge.push E.isOrdEmbedding₁)
  · obtain ⟨a, rfl⟩ := he₁
    refine (E.edgeWeight_ι₁ φ R _ _ a j).trans ?_
    change _ = F.edgeWeight φ R d₀ d₁ (f (E.ι₁ a.1.1)) (f (E.ι₁ a.1.2)) j
    rw [← h.comm₁, ← h.comm₁]
    refine Eq.trans ?_ (F.edgeWeight_ι₁ φ R d₀ d₁ (a.push h.emb₁) j).symm
    exact congrArg (fun l => if j = l then R.weight j else 0)
      (Mark.restrictCol_label h.emb₁ h.deg₁ d₁ a)
  refine (E.edgeWeight_of_notMem φ R _ _ e he₀ he₁ j).trans ?_
  rw [← h.deg _ _ e.2.2]
  refine (F.edgeWeight_of_notMem φ R d₀ d₁ (e.push h.emb) ?_ ?_ j).symm
  · rintro ⟨a, ha⟩
    have hv := congrArg (fun e => ({e.1.1, e.1.2} : Finset (Fin F.T.numVertices))) ha
    obtain ⟨u, hu, hu'⟩ := h.exists_mem₀ _ a.2.2 _ e.2.2 (by simpa [OrdEdge.push] using hv)
    obtain ⟨a, rfl⟩ := h.emb₀.exists_push_edge a hu hu'
    exact he₀ ⟨a, OrdEdge.push_injective h.emb (ha ▸ Subtype.ext
      (Prod.ext (h.comm₀ _).symm (h.comm₀ _).symm))⟩
  · rintro ⟨a, ha⟩
    have hv := congrArg (fun e => ({e.1.1, e.1.2} : Finset (Fin F.T.numVertices))) ha
    obtain ⟨u, hu, hu'⟩ := h.exists_mem₁ _ a.2.2 _ e.2.2 (by simpa [OrdEdge.push] using hv)
    obtain ⟨a, rfl⟩ := h.emb₁.exists_push_edge a hu hu'
    exact he₁ ⟨a, OrdEdge.push_injective h.emb (ha ▸ Subtype.ext
      (Prod.ext (h.comm₁ _).symm (h.comm₁ _).symm))⟩

/-- The weights of the states on a part are those of the whole, the colourings restricted. -/
theorem triangleWeight_eq (t : E.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    E.triangleWeight φ R (Mark.restrictCol h.emb₀ h.deg₀ d₀)
        (Mark.restrictCol h.emb₁ h.deg₁ d₁) t.1.1 t.1.2.1 t.1.2.2 =
      F.triangleWeight φ R d₀ d₁ (f t.1.1) (f t.1.2.1) (f t.1.2.2) := by
  classical
  funext j
  by_cases ht₀ : t ∈ Set.range (OrdTriangle.push E.isOrdEmbedding₀)
  · obtain ⟨a, rfl⟩ := ht₀
    refine (E.triangleWeight_ι₀ φ R _ _ a j).trans ?_
    change _ = F.triangleWeight φ R d₀ d₁ (f (E.ι₀ a.1.1)) (f (E.ι₀ a.1.2.1))
      (f (E.ι₀ a.1.2.2)) j
    rw [← h.comm₀, ← h.comm₀, ← h.comm₀]
    exact (F.triangleWeight_ι₀ φ R d₀ d₁ (a.push h.emb₀) j).symm
  by_cases ht₁ : t ∈ Set.range (OrdTriangle.push E.isOrdEmbedding₁)
  · obtain ⟨a, rfl⟩ := ht₁
    refine (E.triangleWeight_ι₁ φ R _ _ a j).trans ?_
    change _ = F.triangleWeight φ R d₀ d₁ (f (E.ι₁ a.1.1)) (f (E.ι₁ a.1.2.1))
      (f (E.ι₁ a.1.2.2)) j
    rw [← h.comm₁, ← h.comm₁, ← h.comm₁]
    exact (F.triangleWeight_ι₁ φ R d₀ d₁ (a.push h.emb₁) j).symm
  refine (E.triangleWeight_of_notMem φ R _ _ t ht₀ ht₁ j).trans ?_
  refine (F.triangleWeight_of_notMem φ R d₀ d₁ (t.push h.emb) ?_ ?_ j).symm
  · rintro ⟨a, ha⟩
    have hv := congrArg
      (fun t => ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin F.T.numVertices))) ha
    obtain ⟨u, hu, hu'⟩ := h.exists_mem₀ _ a.2.2.2 _ t.2.2.2
      (by simpa [OrdTriangle.push] using hv)
    obtain ⟨a, rfl⟩ := h.emb₀.exists_push_triangle a hu hu'
    exact ht₀ ⟨a, OrdTriangle.push_injective h.emb (ha ▸ Subtype.ext
      (Prod.ext (h.comm₀ _).symm (Prod.ext (h.comm₀ _).symm (h.comm₀ _).symm)))⟩
  · rintro ⟨a, ha⟩
    have hv := congrArg
      (fun t => ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin F.T.numVertices))) ha
    obtain ⟨u, hu, hu'⟩ := h.exists_mem₁ _ a.2.2.2 _ t.2.2.2
      (by simpa [OrdTriangle.push] using hv)
    obtain ⟨a, rfl⟩ := h.emb₁.exists_push_triangle a hu hu'
    exact ht₁ ⟨a, OrdTriangle.push_injective h.emb (ha ▸ Subtype.ext
      (Prod.ext (h.comm₁ _).symm (Prod.ext (h.comm₁ _).symm (h.comm₁ _).symm)))⟩

end IsPart

variable {F₁ : Filling W₁ m₀ m₁} {F₂ : Filling W₂ n₀ n₁} {F : Filling W p₀ p₁}
  {f₁ : Fin F₁.T.numVertices → Fin F.T.numVertices}
  {f₂ : Fin F₂.T.numVertices → Fin F.T.numVertices}
  {a₀ : Fin m₀.T.numVertices → Fin p₀.T.numVertices}
  {a₁ : Fin m₁.T.numVertices → Fin p₁.T.numVertices}
  {b₀ : Fin n₀.T.numVertices → Fin p₀.T.numVertices}
  {b₁ : Fin n₁.T.numVertices → Fin p₁.T.numVertices}

/-- **The value of a filling with two disjoint parts is the product of their values** at the
restricted colourings. -/
theorem value_eq_mul (h₁ : IsPart φ F₁ F f₁ a₀ a₁) (h₂ : IsPart φ F₂ F f₂ b₀ b₁)
    (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (hcov : ∀ s ∈ F.T.faces, (∃ t ∈ F₁.T.faces, t.image f₁ = s) ∨
      ∃ t ∈ F₂.T.faces, t.image f₂ = s)
    (hn : p₀.T.numVertices = m₀.T.numVertices + n₀.T.numVertices)
    (hpure₁ : ∀ t : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (hpure₂ : ∀ t : F₂.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₂.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (d₀ : p₀.Col φ R) (d₁ : p₁.Col φ R) :
    F.value φ R d₁ d₀ =
      F₁.value φ R (Mark.restrictCol h₁.emb₁ h₁.deg₁ d₁)
          (Mark.restrictCol h₁.emb₀ h₁.deg₀ d₀) *
        F₂.value φ R (Mark.restrictCol h₂.emb₁ h₂.deg₁ d₁)
          (Mark.restrictCol h₂.emb₀ h₂.deg₀ d₀) := by
  have hvert : _root_.StateSum.IsUnion (Fin.elim0 : Fin 0 → _) Fin.elim0 f₁ f₂ :=
    { injective₁ := h₁.emb.injective
      injective₂ := h₂.emb.injective
      comm := fun a => a.elim0
      cover := fun v => (hcov {v} (F.T.singleton_mem v)).imp
        (fun ⟨t, _, ht⟩ => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1
            (ht ▸ Finset.mem_singleton_self v : v ∈ t.image f₁)
          exact ⟨b, hb⟩)
        (fun ⟨t, _, ht⟩ => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1
            (ht ▸ Finset.mem_singleton_self v : v ∈ t.image f₂)
          exact ⟨b, hb⟩)
      inter := fun a b hab => absurd hab (hdisj a b) }
  have hexp : F.T.numVertices - p₀.T.numVertices =
      (F₁.T.numVertices - m₀.T.numVertices) + (F₂.T.numVertices - n₀.T.numVertices) := by
    have e₁ := hvert.card_add (fun a => a.elim0)
    have e₂ := Fintype.card_le_of_injective _ F₁.injective₀
    have e₃ := Fintype.card_le_of_injective _ F₂.injective₀
    simp only [Fintype.card_fin] at e₁ e₂ e₃
    omega
  have hglue : IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0))
      F₁.T.complex.toPreAbstractSimplicialComplex F₂.T.complex.toPreAbstractSimplicialComplex
      F.T.complex.toPreAbstractSimplicialComplex Fin.elim0 Fin.elim0 f₁ f₂ :=
    { left₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
      right₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
      left := h₁.emb
      right := h₂.emb
      comm := fun a => a.elim0
      exists_mem := hcov
      inter := fun t₁ ht₁ t₂ _ h => by
        obtain ⟨a, ha⟩ := (F₁.T.complex.isRelLowerSet_faces ht₁).1
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1
          (h ▸ Finset.mem_image_of_mem f₁ ha : f₁ a ∈ t₂.image f₂)
        exact absurd hb.symm (hdisj a b)
      card_le := fun s hs => absurd hs (Set.notMem_empty s) }
  have hkey := _root_.StateSum.positionalSum_eq_mul hglue rfl (gp := R.gp) (gn := R.gn)
    (Q := ∅) (Q₁ := ∅) (Q₂ := ∅) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (F₁.comp_mem_signedOrderings F h₁.emb h₁.sign)
    (F₂.comp_mem_signedOrderings F h₂.emb h₂.sign)
    (h₁.edgeWeight_eq φ R d₀ d₁) (h₂.edgeWeight_eq φ R d₀ d₁)
    (h₁.triangleWeight_eq φ R d₀ d₁) (h₂.triangleWeight_eq φ R d₀ d₁)
    (F₁.finite_support_term φ R _ _ hpure₁ _) (F₂.finite_support_term φ R _ _ hpure₂ _)
  simp only [value, hkey, hexp, pow_add]
  ring

section Union

variable (D₀ : W₁.xBase₀.DisjointUnion W₂.xBase₀ W.xBase₀)
  (D₁ : W₁.xBase₁.DisjointUnion W₂.xBase₁ W.xBase₁)
  {F₁ : Filling W₁ m₀ m₁} {F₂ : Filling W₂ n₀ n₁}
  {F : Filling W (m₀.union D₀ n₀) (m₁.union D₁ n₁)}
  {f₁ : Fin F₁.T.numVertices → Fin F.T.numVertices}
  {f₂ : Fin F₂.T.numVertices → Fin F.T.numVertices}

/-- A filling between marks of disjoint unions that consists of fillings of the pieces has the
first one as a part. -/
theorem isPart_inl (hf₁ : IsOrdEmbedding f₁ F₁.T.complex.toPreAbstractSimplicialComplex
      F.T.complex.toPreAbstractSimplicialComplex)
    (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (h₀ : ∀ v, F.ι₀ (m₀.unionInl D₀ n₀ v) = f₁ (F₁.ι₀ v))
    (h₁ : ∀ v, F.ι₁ (m₁.unionInl D₁ n₁ v) = f₁ (F₁.ι₁ v))
    (h₀' : ∀ v, F.ι₀ (m₀.unionInr D₀ n₀ v) = f₂ (F₂.ι₀ v))
    (h₁' : ∀ v, F.ι₁ (m₁.unionInr D₁ n₁ v) = f₂ (F₂.ι₁ v))
    (hdeg : ∀ u v, {u, v} ∈ F₁.T.faces → F.deg φ (f₁ u) (f₁ v) = F₁.deg φ u v)
    (hsign : ∀ (s : F₁.T.Simplex 3) (s' : F.T.Simplex 3), s'.1 = s.1.image f₁ →
      F.sign s' = F₁.sign s) :
    IsPart φ F₁ F f₁ (m₀.unionInl D₀ n₀) (m₁.unionInl D₁ n₁) where
  emb := hf₁
  emb₀ := m₀.isOrdEmbedding_unionInl D₀ n₀
  emb₁ := m₁.isOrdEmbedding_unionInl D₁ n₁
  comm₀ := h₀
  comm₁ := h₁
  exists_mem₀ s hs t _ hst := by
    rcases (m₀.mem_union_faces D₀ n₀).1 hs with h | ⟨u, hu, rfl⟩
    · exact h
    · obtain ⟨b, hb⟩ := (n₀.T.complex.isRelLowerSet_faces hu).1
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hst ▸ Finset.mem_image_of_mem F.ι₀
        (Finset.mem_image_of_mem (m₀.unionInr D₀ n₀) hb) : _ ∈ t.image f₁)
      exact absurd (ha.trans (h₀' b)) (hdisj _ _)
  exists_mem₁ s hs t _ hst := by
    rcases (m₁.mem_union_faces D₁ n₁).1 hs with h | ⟨u, hu, rfl⟩
    · exact h
    · obtain ⟨b, hb⟩ := (n₁.T.complex.isRelLowerSet_faces hu).1
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hst ▸ Finset.mem_image_of_mem F.ι₁
        (Finset.mem_image_of_mem (m₁.unionInr D₁ n₁) hb) : _ ∈ t.image f₁)
      exact absurd (ha.trans (h₁' b)) (hdisj _ _)
  deg := hdeg
  sign := hsign

/-- A filling between marks of disjoint unions that consists of fillings of the pieces has the
second one as a part. -/
theorem isPart_inr (hf₂ : IsOrdEmbedding f₂ F₂.T.complex.toPreAbstractSimplicialComplex
      F.T.complex.toPreAbstractSimplicialComplex)
    (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (h₀ : ∀ v, F.ι₀ (m₀.unionInl D₀ n₀ v) = f₁ (F₁.ι₀ v))
    (h₁ : ∀ v, F.ι₁ (m₁.unionInl D₁ n₁ v) = f₁ (F₁.ι₁ v))
    (h₀' : ∀ v, F.ι₀ (m₀.unionInr D₀ n₀ v) = f₂ (F₂.ι₀ v))
    (h₁' : ∀ v, F.ι₁ (m₁.unionInr D₁ n₁ v) = f₂ (F₂.ι₁ v))
    (hdeg : ∀ u v, {u, v} ∈ F₂.T.faces → F.deg φ (f₂ u) (f₂ v) = F₂.deg φ u v)
    (hsign : ∀ (s : F₂.T.Simplex 3) (s' : F.T.Simplex 3), s'.1 = s.1.image f₂ →
      F.sign s' = F₂.sign s) :
    IsPart φ F₂ F f₂ (m₀.unionInr D₀ n₀) (m₁.unionInr D₁ n₁) where
  emb := hf₂
  emb₀ := m₀.isOrdEmbedding_unionInr D₀ n₀
  emb₁ := m₁.isOrdEmbedding_unionInr D₁ n₁
  comm₀ := h₀'
  comm₁ := h₁'
  exists_mem₀ s hs t _ hst := by
    rcases (m₀.mem_union_faces D₀ n₀).1 hs with ⟨u, hu, rfl⟩ | h
    · obtain ⟨a, ha⟩ := (m₀.T.complex.isRelLowerSet_faces hu).1
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hst ▸ Finset.mem_image_of_mem F.ι₀
        (Finset.mem_image_of_mem (m₀.unionInl D₀ n₀) ha) : _ ∈ t.image f₂)
      exact absurd ((h₀ a).symm.trans hb.symm) (hdisj _ _)
    · exact h
  exists_mem₁ s hs t _ hst := by
    rcases (m₁.mem_union_faces D₁ n₁).1 hs with ⟨u, hu, rfl⟩ | h
    · obtain ⟨a, ha⟩ := (m₁.T.complex.isRelLowerSet_faces hu).1
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hst ▸ Finset.mem_image_of_mem F.ι₁
        (Finset.mem_image_of_mem (m₁.unionInl D₁ n₁) ha) : _ ∈ t.image f₂)
      exact absurd ((h₁ a).symm.trans hb.symm) (hdisj _ _)
    · exact h
  deg := hdeg
  sign := hsign

/-- **Between marks of disjoint unions the value is the Kronecker product** of the values of the
two parts. -/
theorem value_union
    (h₁ : IsPart φ F₁ F f₁ (m₀.unionInl D₀ n₀) (m₁.unionInl D₁ n₁))
    (h₂ : IsPart φ F₂ F f₂ (m₀.unionInr D₀ n₀) (m₁.unionInr D₁ n₁))
    (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (hcov : ∀ s ∈ F.T.faces, (∃ t ∈ F₁.T.faces, t.image f₁ = s) ∨
      ∃ t ∈ F₂.T.faces, t.image f₂ = s)
    (hpure₁ : ∀ t : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (hpure₂ : ∀ t : F₂.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₂.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3) :
    (F.value φ R).submatrix (m₁.unionColEquiv D₁ n₁ φ R).symm
        (m₀.unionColEquiv D₀ n₀ φ R).symm = F₁.value φ R ⊗ₖ F₂.value φ R := by
  ext ⟨c₁, c₂⟩ ⟨d₁, d₂⟩
  have hc := (m₁.unionColEquiv D₁ n₁ φ R).apply_symm_apply (c₁, c₂)
  have hd := (m₀.unionColEquiv D₀ n₀ φ R).apply_symm_apply (d₁, d₂)
  simp only [Mark.unionColEquiv_apply, Prod.mk.injEq] at hc hd
  rw [Matrix.submatrix_apply, value_eq_mul φ R h₁ h₂ hdisj hcov rfl hpure₁ hpure₂]
  exact congrArg₂ (· * ·) (congrArg₂ (F₁.value φ R) hc.1 hd.1)
    (congrArg₂ (F₂.value φ R) hc.2 hd.2)

end Union

end Filling

end HQFT.StateSum

end
