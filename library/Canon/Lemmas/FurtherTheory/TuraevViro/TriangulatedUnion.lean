import Canon.Lemmas.FurtherTheory.TuraevViro.Subtriangulation
import Canon.Lemmas.StateSum.Graded.Glue
import Canon.Lemmas.Triangulation.HollowTriangle

/-!
# Triangulated unions

If a triangulated space is the union of two triangulated subspaces that meet in a triangulated
subspace of each, its complex is the union of theirs.

* `FurtherTheory.IsSubtriangulation.exists_simplex_union`: the simplices.
* `FurtherTheory.IsSubtriangulation.isGluing`: the complexes.
* `FurtherTheory.IsSubtriangulation.isGluing_bot`: those of a disjoint union.
-/

open PreAbstractSimplicialComplex

noncomputable section

namespace FurtherTheory.IsSubtriangulation

variable {S S₁ S₂ Z : Type} [TopologicalSpace S] [TopologicalSpace S₁] [TopologicalSpace S₂]
  [TopologicalSpace Z] {T₀ : TriangulationB S} {T₁ : TriangulationB S₁} {T₂ : TriangulationB S₂}
  {T : TriangulationB Z} {i₁ : C(S, S₁)} {i₂ : C(S, S₂)} {j₁ : C(S₁, Z)} {j₂ : C(S₂, Z)}
  {ι₁ : Fin T₀.numVertices → Fin T₁.numVertices} {ι₂ : Fin T₀.numVertices → Fin T₂.numVertices}
  {f₁ : Fin T₁.numVertices → Fin T.numVertices} {f₂ : Fin T₂.numVertices → Fin T.numVertices}

/-- An embedding of complexes. -/
theorem isOrdEmbedding (h : IsSubtriangulation T₁ T j₁ f₁) :
    IsOrdEmbedding f₁ T₁.complex.toPreAbstractSimplicialComplex
      T.complex.toPreAbstractSimplicialComplex :=
  ⟨h.strictMono.injective, fun _ _ hab _ => h.strictMono hab, h.image_mem⟩

variable (h₁ : IsSubtriangulation T₁ T j₁ f₁) (h₂ : IsSubtriangulation T₂ T j₂ f₂)
include h₁ h₂

/-- A simplex of a union lies in one of the parts. -/
theorem exists_simplex_union (hcov : ∀ z, (∃ a, j₁ a = z) ∨ ∃ b, j₂ b = z) {d : ℕ}
    (s : T.Simplex d) : (∃ r, h₁.simplex r = s) ∨ ∃ r, h₂.simplex r = s :=
  (hcov (s.toSingular stdSimplex.barycenter)).imp (fun ⟨_, hx⟩ => h₁.exists_simplex_eq s hx)
    fun ⟨_, hx⟩ => h₂.exists_simplex_eq s hx

/-- A face of the complex of a union is one of a part. -/
theorem exists_mem_union (hcov : ∀ z, (∃ a, j₁ a = z) ∨ ∃ b, j₂ b = z) (s : Finset _)
    (hs : s ∈ T.complex.toPreAbstractSimplicialComplex.faces) :
    (∃ r ∈ T₁.complex.toPreAbstractSimplicialComplex.faces, r.image f₁ = s) ∨
      ∃ r ∈ T₂.complex.toPreAbstractSimplicialComplex.faces, r.image f₂ = s := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.2 (T.nonempty_of_mem s hs)).ne'
  exact (exists_simplex_union h₁ h₂ hcov (⟨s, hs, hd⟩ : T.Simplex d)).imp
    (fun ⟨r, hr⟩ => ⟨r.1, r.2.1, congrArg Subtype.val hr⟩)
    fun ⟨r, hr⟩ => ⟨r.1, r.2.1, congrArg Subtype.val hr⟩

/-- A common simplex of the parts is one of the common part. -/
theorem exists_simplex_inter (h₀ : IsSubtriangulation T₀ T₁ i₁ ι₁)
    (hinter : ∀ a b, j₁ a = j₂ b → ∃ y, i₁ y = a) {d : ℕ} {r₁ : T₁.Simplex d} {r₂ : T₂.Simplex d}
    (h : h₁.simplex r₁ = h₂.simplex r₂) : ∃ r, h₀.simplex r = r₁ := by
  have e := h₁.toSingular_simplex r₁ stdSimplex.barycenter
  rw [h, h₂.toSingular_simplex] at e
  obtain ⟨y, hy⟩ := hinter _ _ e.symm
  exact h₀.exists_simplex_eq r₁ hy

/-- **The complex of a union.** -/
theorem isGluing (h₀₁ : IsSubtriangulation T₀ T₁ i₁ ι₁) (h₀₂ : IsSubtriangulation T₀ T₂ i₂ ι₂)
    (hcomm : ∀ y, j₁ (i₁ y) = j₂ (i₂ y)) (hcov : ∀ z, (∃ a, j₁ a = z) ∨ ∃ b, j₂ b = z)
    (hinter : ∀ a b, j₁ a = j₂ b → ∃ y, i₁ y = a) (hcard : ∀ s ∈ T₀.faces, s.card ≤ 3) :
    IsGluing T₀.complex.toPreAbstractSimplicialComplex T₁.complex.toPreAbstractSimplicialComplex
      T₂.complex.toPreAbstractSimplicialComplex T.complex.toPreAbstractSimplicialComplex
      ι₁ ι₂ f₁ f₂ where
  left₀ := h₀₁.isOrdEmbedding
  right₀ := h₀₂.isOrdEmbedding
  left := h₁.isOrdEmbedding
  right := h₂.isOrdEmbedding
  comm v := T.complex.vertex_injective (T.toHomeomorph.injective (by
    rw [h₁.vertex_eq, h₂.vertex_eq, h₀₁.vertex_eq, h₀₂.vertex_eq, hcomm]))
  exists_mem := exists_mem_union h₁ h₂ hcov
  inter r₁ hr₁ r₂ hr₂ he := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_pos.2 (T₁.nonempty_of_mem r₁ hr₁)).ne'
    have hd₂ : r₂.card = d + 1 := by
      rw [← Finset.card_image_of_injective r₂ h₂.strictMono.injective, ← he,
        Finset.card_image_of_injective r₁ h₁.strictMono.injective, hd]
    obtain ⟨r, hr⟩ := exists_simplex_inter h₁ h₂ h₀₁ hinter
      (r₁ := (⟨r₁, hr₁, hd⟩ : T₁.Simplex d)) (r₂ := (⟨r₂, hr₂, hd₂⟩ : T₂.Simplex d))
      (Subtype.ext he)
    exact ⟨r.1, r.2.1, congrArg Subtype.val hr⟩
  card_le := hcard

/-- **The complex of a disjoint union.** -/
theorem isGluing_bot (hcov : ∀ z, (∃ a, j₁ a = z) ∨ ∃ b, j₂ b = z) (hne : ∀ a b, j₁ a ≠ j₂ b) :
    IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0)) T₁.complex.toPreAbstractSimplicialComplex
      T₂.complex.toPreAbstractSimplicialComplex T.complex.toPreAbstractSimplicialComplex
      Fin.elim0 Fin.elim0 f₁ f₂ where
  left₀ := ⟨Function.injective_of_subsingleton _, nofun, nofun⟩
  right₀ := ⟨Function.injective_of_subsingleton _, nofun, nofun⟩
  left := h₁.isOrdEmbedding
  right := h₂.isOrdEmbedding
  comm := nofun
  exists_mem := exists_mem_union h₁ h₂ hcov
  inter r₁ hr₁ r₂ _ he := by
    obtain ⟨a, ha⟩ := T₁.nonempty_of_mem r₁ hr₁
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem f₁ ha)
    exact (hne _ _ ((h₁.vertex_eq a).symm.trans (hb ▸ h₂.vertex_eq b))).elim
  card_le := nofun

/-- The vertices of a disjoint union are those of the parts. -/
theorem bijective_vertex (hcov : ∀ z, (∃ a, j₁ a = z) ∨ ∃ b, j₂ b = z) (hne : ∀ a b, j₁ a ≠ j₂ b) :
    Function.Bijective (Sum.elim f₁ f₂) := by
  refine ⟨h₁.strictMono.injective.sumElim h₂.strictMono.injective fun a b hab =>
    hne _ _ ((h₁.vertex_eq a).symm.trans (hab ▸ h₂.vertex_eq b)), fun v => ?_⟩
  rcases exists_mem_union h₁ h₂ hcov {v} (T.singleton_mem v) with ⟨r, -, hr⟩ | ⟨r, -, hr⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hr ▸ Finset.mem_singleton_self v)
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hr ▸ Finset.mem_singleton_self v)
    exact ⟨Sum.inr x, hx⟩

end FurtherTheory.IsSubtriangulation

end
