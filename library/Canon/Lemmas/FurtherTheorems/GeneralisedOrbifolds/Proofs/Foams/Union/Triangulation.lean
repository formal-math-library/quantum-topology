/-
The disjoint union of two triangulated bordisms.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.MergeOrders
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.TriangulationPart

/-!
# Disjoint unions of triangulated bordisms

Two triangulated bordisms with empty outgoing ends make up a triangulation of their disjoint union.
Its vertices are in an order that extends those of the parts and that of a given triangulation of
the incoming end.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isPart_sum`.
-/

open DefectTQFT DefectTQFT.OrderedTriangulation Function Set FieldTheoryResults.Orbifold
open HQFT.StateSum (exists_extend_mem_stdRealization)
open TriangulationB (apply_eq_of_comp_eq toSingular_eq_comp)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Sum

variable {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] {T₁ : TriangulationB M₁}
  {T₂ : TriangulationB M₂}

/-- The vertices of a disjoint union. -/
private def sumVertices (T₁ : TriangulationB M₁) (T₂ : TriangulationB M₂) :
    Fin T₁.numVertices ⊕ Fin T₂.numVertices ≃ Fin (T₁.sum T₂).numVertices :=
  finSumFinEquiv

variable {n : ℕ} (σ : Fin T₁.numVertices ⊕ Fin T₂.numVertices ≃ Fin n)

/-- The triangulation of a disjoint union with its vertices numbered by `σ`. -/
private def union : TriangulationB (M₁ ⊕ M₂) :=
  reindex (T₁.sum T₂) ((sumVertices T₁ T₂).symm.trans σ)

/-- The vertices of the union. -/
private def vertex (v : Fin T₁.numVertices ⊕ Fin T₂.numVertices) : Fin (union σ).numVertices :=
  σ v

private theorem renumber (v : Fin T₁.numVertices ⊕ Fin T₂.numVertices) :
    (sumVertices T₁ T₂).symm.trans σ (sumVertices T₁ T₂ v) = vertex σ v :=
  congrArg σ (Equiv.symm_apply_apply _ v)

private theorem mem_union_faces {s : Finset (Fin (union σ).numVertices)} : s ∈ (union σ).faces ↔
    (∃ r ∈ T₁.faces, r.image (vertex σ ∘ Sum.inl) = s) ∨
      ∃ r ∈ T₂.faces, r.image (vertex σ ∘ Sum.inr) = s := by
  have hl (r : Finset (Fin T₁.numVertices)) : (r.image (inlV (T₂ := T₂))).image
      ((sumVertices T₁ T₂).symm.trans σ) = r.image (vertex σ ∘ Sum.inl) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun v _ => renumber σ (.inl v)
  have hr (r : Finset (Fin T₂.numVertices)) : (r.image (inrV (T₁ := T₁))).image
      ((sumVertices T₁ T₂).symm.trans σ) = r.image (vertex σ ∘ Sum.inr) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun v _ => renumber σ (.inr v)
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces _ _ hs
    rcases mem_sum_faces.1 ht with ⟨r, h, rfl⟩ | ⟨r, h, rfl⟩
    exacts [.inl ⟨r, h, (hl r).symm⟩, .inr ⟨r, h, (hr r).symm⟩]
  · rintro (⟨r, h, rfl⟩ | ⟨r, h, rfl⟩)
    · exact hl r ▸ (mem_reindex_faces _ _).2 (image_inlV_mem.2 h)
    · exact hr r ▸ (mem_reindex_faces _ _).2 (image_inrV_mem.2 h)

private theorem union_apply_inl (y : T₁.complex.stdRealization)
    (z : (union σ).complex.stdRealization) (h : ∀ v, z.1 ((vertex σ ∘ Sum.inl) v) = y.1 v) :
    (union σ).toHomeomorph z = Sum.inl (T₁.toHomeomorph y) :=
  sum_apply_inlV y (reindexHomeomorph _ _ z) fun v =>
    (congrArg z.1 (renumber σ (.inl v))).trans (h v)

private theorem union_apply_inr (y : T₂.complex.stdRealization)
    (z : (union σ).complex.stdRealization) (h : ∀ v, z.1 ((vertex σ ∘ Sum.inr) v) = y.1 v) :
    (union σ).toHomeomorph z = Sum.inr (T₂.toHomeomorph y) :=
  sum_apply_inrV y (reindexHomeomorph _ _ z) fun v =>
    (congrArg z.1 (renumber σ (.inr v))).trans (h v)

end Sum

section End

variable {X₁ X₂ : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X₁}
  {τ₂ : OrderedTriangulation X₂} {τ : OrderedTriangulation (X₁.sum X₂)}
  {a : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {b : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  (h : IsSum (X := X₁) (Y := X₂) τ τ₁ τ₂ a b)

/-- The vertices of an end of a disjoint union are those of the ends of the parts. -/
private def endVertices : Fin τ₁.toTriangulation.numVertices ⊕ Fin τ₂.toTriangulation.numVertices ≃
    Fin τ.toTriangulation.numVertices :=
  (sumVertices _ _).trans h.equiv

private theorem endVertices_inl (v : Fin τ₁.toTriangulation.numVertices) :
    endVertices h (.inl v) = a v :=
  h.equiv_inlV v

private theorem endVertices_inr (v : Fin τ₂.toTriangulation.numVertices) :
    endVertices h (.inr v) = b v :=
  h.equiv_inrV v

variable {M₁ M₂ : Type} [TopologicalSpace M₁]
  [TopologicalSpace M₂] {T₁ : TriangulationB M₁} {T₂ : TriangulationB M₂} {n : ℕ}
  (σ : Fin T₁.numVertices ⊕ Fin T₂.numVertices ≃ Fin n)
  {j₁ : Fin τ₁.toTriangulation.numVertices → Fin T₁.numVertices}
  {j₂ : Fin τ₂.toTriangulation.numVertices → Fin T₂.numVertices}

/-- The vertices of an end in the union, when those of the ends of the parts are given. -/
private def endVertex (j₁ : Fin τ₁.toTriangulation.numVertices → Fin T₁.numVertices)
    (j₂ : Fin τ₂.toTriangulation.numVertices → Fin T₂.numVertices)
    (v : Fin τ.toTriangulation.numVertices) : Fin (union σ).numVertices :=
  vertex σ (Sum.map j₁ j₂ ((endVertices h).symm v))

private theorem endVertex_left (v : Fin τ₁.toTriangulation.numVertices) :
    endVertex h σ j₁ j₂ (a v) = (vertex σ ∘ Sum.inl) (j₁ v) := by
  rw [endVertex, ← endVertices_inl h, Equiv.symm_apply_apply, Sum.map_inl, comp_apply]

private theorem endVertex_right (v : Fin τ₂.toTriangulation.numVertices) :
    endVertex h σ j₁ j₂ (b v) = (vertex σ ∘ Sum.inr) (j₂ v) := by
  rw [endVertex, ← endVertices_inr h, Equiv.symm_apply_apply, Sum.map_inr, comp_apply]

private theorem image_endVertex_mem (h₁ : ∀ s ∈ τ₁.toTriangulation.faces, s.image j₁ ∈ T₁.faces)
    (h₂ : ∀ s ∈ τ₂.toTriangulation.faces, s.image j₂ ∈ T₂.faces)
    {s : Finset (Fin τ.toTriangulation.numVertices)} (hs : s ∈ τ.toTriangulation.faces) :
    s.image (endVertex h σ j₁ j₂) ∈ (union σ).faces := by
  rcases h.exists_of_mem hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine (mem_union_faces σ).2 (Or.inl ⟨_, h₁ t ht, ?_⟩)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (endVertex_left h σ v).symm
  · refine (mem_union_faces σ).2 (Or.inr ⟨_, h₂ t ht, ?_⟩)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (endVertex_right h σ v).symm

private theorem apply_endVertex (hl : Injective (vertex σ ∘ Sum.inl))
    (hr : Injective (vertex σ ∘ Sum.inr)) (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (h₁ : ∀ s ∈ τ₁.toTriangulation.faces, s.image j₁ ∈ T₁.faces)
    (h₂ : ∀ s ∈ τ₂.toTriangulation.faces, s.image j₂ ∈ T₂.faces) {c₁ : X₁.carrier → M₁}
    {c₂ : X₂.carrier → M₂}
    (hc₁ : ∀ (y : τ₁.toTriangulation.complex.stdRealization) (z : T₁.complex.stdRealization),
      (∀ v, z.1 (j₁ v) = y.1 v) → T₁.toHomeomorph z = c₁ (τ₁.toTriangulation.toHomeomorph y))
    (hc₂ : ∀ (y : τ₂.toTriangulation.complex.stdRealization) (z : T₂.complex.stdRealization),
      (∀ v, z.1 (j₂ v) = y.1 v) → T₂.toHomeomorph z = c₂ (τ₂.toTriangulation.toHomeomorph y))
    (y : τ.toTriangulation.complex.stdRealization) (z : (union σ).complex.stdRealization)
    (hz : ∀ v, z.1 (endVertex h σ j₁ j₂ v) = y.1 v) :
    (union σ).toHomeomorph z = Sum.map c₁ c₂ (τ.toTriangulation.toHomeomorph y) := by
  rcases h.exists_extend y with ⟨w, hw⟩ | ⟨w, hw⟩
  · have e (v) : y.1 (a v) = w.1 v := by
      rw [hw, h.strictMono_left.injective.extend_apply]
    obtain ⟨x, hx⟩ := exists_extend_mem_stdRealization hj₁ h₁ w
    have hx' (v) : x.1 (j₁ v) = w.1 v := by rw [hx, hj₁.extend_apply]
    rw [h.left_apply w y e, union_apply_inl σ x z (apply_eq_of_comp_eq (A := τ₁.toTriangulation)
      hl hj₁ w x z hx' fun v => by rw [← endVertex_left h σ, hz, e]), hc₁ w x hx']
    rfl
  · have e (v) : y.1 (b v) = w.1 v := by
      rw [hw, h.strictMono_right.injective.extend_apply]
    obtain ⟨x, hx⟩ := exists_extend_mem_stdRealization hj₂ h₂ w
    have hx' (v) : x.1 (j₂ v) = w.1 v := by rw [hx, hj₂.extend_apply]
    rw [h.right_apply w y e, union_apply_inr σ x z (apply_eq_of_comp_eq (A := τ₂.toTriangulation)
      hr hj₂ w x z hx' fun v => by rw [← endVertex_right h σ, hz, e]), hc₂ w x hx']
    rfl

end End

variable {X₁ X₂ Y₁ Y₂ : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁}
  {W₂ : BordismB X₂ Y₂} {τ₁ : OrderedTriangulation X₁} {τ₂ : OrderedTriangulation X₂}
  {τ₁' : OrderedTriangulation Y₁} {τ₂' : OrderedTriangulation Y₂}
  {τ : OrderedTriangulation (X₁.sum X₂)} {τ' : OrderedTriangulation (Y₁.sum Y₂)}
  {a : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {b : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- A triangulation of the empty space has no vertices. -/
private theorem isEmpty_vertices {M : Type} [TopologicalSpace M] [IsEmpty M]
    (T : TriangulationB M) : IsEmpty (Fin T.numVertices) :=
  ⟨fun v => isEmptyElim (T.toHomeomorph (corner T v))⟩

/-- A triangulation of the empty space has no simplices. -/
private theorem notMem_faces {M : Type} [TopologicalSpace M] [IsEmpty M] (T : TriangulationB M)
    (s : Finset (Fin T.numVertices)) : s ∉ T.faces := fun hs =>
  (isEmpty_vertices T).false (T.nonempty_of_mem s hs).choose

/-- **The disjoint union of two triangulated bordisms** with empty outgoing ends. -/
theorem exists_isPart_sum [IsEmpty Y₁.carrier] [IsEmpty Y₂.carrier]
    (h : IsSum (X := X₁) (Y := X₂) τ τ₁ τ₂ a b) (t₁ : BordismTriangulation W₁ τ₁ τ₁')
    (t₂ : BordismTriangulation W₂ τ₂ τ₂') :
    ∃ (t : BordismTriangulation (W₁.sum W₂) τ τ')
      (α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      IsPart t₁ t α Sum.inl ∧ IsPart t₂ t β Sum.inr ∧ Bijective (Sum.elim α β) := by
  have ha : endVertices h ∘ Sum.inl = a := funext (endVertices_inl h)
  have hb : endVertices h ∘ Sum.inr = b := funext (endVertices_inr h)
  obtain ⟨σ, hl, hr, hσ⟩ := exists_merge_orders t₁.strictMono_inVertex t₂.strictMono_inVertex
    (endVertices h) (by rw [ha]; exact h.strictMono_left) (by rw [hb]; exact h.strictMono_right)
  replace hl : StrictMono (vertex σ ∘ Sum.inl) := hl
  replace hr : StrictMono (vertex σ ∘ Sum.inr) := hr
  have hT : (union σ).IsOfClass (𝓡∂ (2 + 1)) 1 := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    rcases (mem_union_faces σ).1 hs with ⟨r, h, rfl⟩ | ⟨r, h, rfl⟩
    · exact t₁.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inl (n := ∞) p)
        (by simp) hl.injective (union_apply_inl σ) h
    · exact t₂.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inr (n := ∞) p)
        (by simp) hr.injective (union_apply_inr σ) h
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle (W₁.sum W₂).orientation
    finrank_euclideanSpace_fin
  have : IsEmpty (Y₁.sum Y₂).carrier := inferInstanceAs (IsEmpty (Y₁.carrier ⊕ Y₂.carrier))
  have := isEmpty_vertices τ'.toTriangulation
  let t : BordismTriangulation (W₁.sum W₂) τ τ' :=
    { toTriangulation := union σ
      isOfClass := hT
      sign := ε
      isFundamentalCycle := hε
      inVertex := endVertex h σ t₁.inVertex t₂.inVertex
      outVertex := isEmptyElim
      strictMono_inVertex := fun u v huv => hσ _ _ (by
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      strictMono_outVertex := fun u => isEmptyElim u
      inVertex_mem := fun _ => image_endVertex_mem h σ t₁.inVertex_mem t₂.inVertex_mem
      outVertex_mem := fun s hs => (notMem_faces _ s hs).elim
      inVertex_apply := fun y z r hr' hz => (apply_endVertex h σ hl.injective hr.injective
        t₁.strictMono_inVertex.injective t₂.strictMono_inVertex.injective t₁.inVertex_mem
        t₂.inVertex_mem (fun y z => t₁.inVertex_apply y z r hr')
        (fun y z => t₂.inVertex_apply y z r hr') y z hz).trans (by
          rcases τ.toTriangulation.toHomeomorph y with x | x <;> rfl)
      outVertex_apply := fun y => isEmptyElim (τ'.toTriangulation.toHomeomorph y) }
  have hne (u v) : (vertex σ ∘ Sum.inl) u ≠ (vertex σ ∘ Sum.inr) v := fun e =>
    Sum.inl_ne_inr (σ.injective e)
  refine ⟨t, vertex σ ∘ Sum.inl, vertex σ ∘ Sum.inr, ?_, ?_, ?_⟩
  · refine ⟨hl, fun s hs => (mem_union_faces σ).2 (.inl ⟨s, hs, rfl⟩), fun s hs v hv => ?_,
      union_apply_inl σ, fun s s' e => ?_, fun r => ?_, fun r => ?_⟩
    · rcases (mem_union_faces σ).1 hs with h1 | ⟨r, -, rfl⟩
      · exact h1
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hv
        exact absurd hw.symm (hne v w)
    · exact t₁.isOfClass.sign_eq_of_injective hT t₁.isFundamentalCycle hε ContMDiff.inl
        Sum.inl_injective (fun x _ => Manifold.Orientation.preserves_inl _ _ x)
        (toSingular_eq_comp hl (union_apply_inl σ) s s' e)
    · exact exists_image_eq_iff hl.injective hne h.left_mem (fun q => h.exists_of_mem)
        τ₂.toTriangulation.nonempty_of_mem (endVertex_left h σ) (endVertex_right h σ) r
    · exact iff_of_false (fun ⟨q, hq, _⟩ => notMem_faces _ q hq) fun ⟨q, hq, _⟩ =>
        notMem_faces _ q hq
  · refine ⟨hr, fun s hs => (mem_union_faces σ).2 (.inr ⟨s, hs, rfl⟩), fun s hs v hv => ?_,
      union_apply_inr σ, fun s s' e => ?_, fun r => ?_, fun r => ?_⟩
    · rcases (mem_union_faces σ).1 hs with ⟨r, -, rfl⟩ | h1
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hv
        exact absurd hw (hne w v)
      · exact h1
    · exact t₂.isOfClass.sign_eq_of_injective hT t₂.isFundamentalCycle hε ContMDiff.inr
        Sum.inr_injective (fun x _ => Manifold.Orientation.preserves_inr _ _ x)
        (toSingular_eq_comp hr (union_apply_inr σ) s s' e)
    · exact exists_image_eq_iff hr.injective (fun u v => (hne v u).symm) h.right_mem
        (fun q hq => (h.exists_of_mem hq).symm) τ₁.toTriangulation.nonempty_of_mem
        (endVertex_right h σ) (endVertex_left h σ) r
    · exact iff_of_false (fun ⟨q, hq, _⟩ => notMem_faces _ q hq) fun ⟨q, hq, _⟩ =>
        notMem_faces _ q hq
  · rw [Sum.elim_comp_inl_inr]
    exact σ.bijective

end FurtherTheorems.GeneralisedOrbifolds

end
