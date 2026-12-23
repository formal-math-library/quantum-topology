/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarTriangulation
import Canon.Lemmas.SimplicialComplex.CollarEmbedding

/-!
# The two ends of the collar of a marked surface

The vertices of the top and of the bottom of the collar carry the triangulation of the surface to
the slices of the cylinder at the levels one and zero.  An end contains with some vertices every
simplex that they span, and every other neighbour of a vertex of an end comes after it.

## Main definitions

* `HQFT.StateSum.Mark.collarTop`, `HQFT.StateSum.Mark.collarBottom`

## Main results

* `HQFT.StateSum.Mark.apply_collarTop`, `HQFT.StateSum.Mark.apply_collarBottom`
* `HQFT.StateSum.Mark.numVertices_collarTriangulation`
-/

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex.CollarVertex
open PreAbstractSimplicialComplex (CollarVertex mem_collar_self)
open InstantonFloer Manifold Manifold.ProdOverHalfSpace
open scoped Manifold

universe u v'

noncomputable section

namespace PreAbstractSimplicialComplex.CollarVertex

variable {U V : Type*} [LinearOrder U] [LinearOrder V]

theorem top_strictMono : StrictMono (top : V → CollarVertex U V) := fun a b h =>
  (Sum.Lex.inl_lt_inl_iff.2 h : (toLex (Sum.inl a) : V ⊕ₗ (U ⊕ₗ Colex (Finset U))) <
    toLex (Sum.inl b))

theorem bottom_strictMono : StrictMono (bottom : U → CollarVertex U V) := fun a b h =>
  (Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inl_lt_inl_iff.2 h) :
    (toLex (Sum.inr (toLex (Sum.inl a))) : V ⊕ₗ (U ⊕ₗ Colex (Finset U))) <
      toLex (Sum.inr (toLex (Sum.inl b))))

end PreAbstractSimplicialComplex.CollarVertex

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : XManifold.{u} X x 2} (m : Mark x M)

/-- The vertices of the top of the collar. -/
def Mark.collarTop (v : Fin m.T.numVertices) : Fin m.collarTriangulation.numVertices :=
  (m.T.complex.exists_collarVertex_eq (a := top v) (m.T.singleton_mem v)).choose

/-- The vertices of the bottom of the collar. -/
def Mark.collarBottom (v : Fin m.T.numVertices) : Fin m.collarTriangulation.numVertices :=
  (m.T.complex.exists_collarVertex_eq (a := bottom v) (m.T.singleton_mem v)).choose

theorem Mark.collarVertex_collarTop (v : Fin m.T.numVertices) :
    m.T.complex.collarVertex (m.collarTop v) = top v :=
  (m.T.complex.exists_collarVertex_eq (a := top v) (m.T.singleton_mem v)).choose_spec

theorem Mark.collarVertex_collarBottom (v : Fin m.T.numVertices) :
    m.T.complex.collarVertex (m.collarBottom v) = bottom v :=
  (m.T.complex.exists_collarVertex_eq (a := bottom v) (m.T.singleton_mem v)).choose_spec

variable {e : Fin m.T.numVertices → CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)}
  {ι : Fin m.T.numVertices → Fin m.collarTriangulation.numVertices}

/-- An end keeps the order of the vertices. -/
theorem Mark.strictMono_collarEnd (he : StrictMono e)
    (hι : ∀ v, m.T.complex.collarVertex (ι v) = e v) : StrictMono ι := fun a b h =>
  m.T.complex.collarVertex.lt_iff_lt.1 (by rw [hι, hι]; exact he h)

/-- An end contains the simplices of the surface. -/
theorem Mark.image_collarEnd_mem (hcar : ∀ v, (e v).carrier = {v})
    (hnc : ∀ v σ, e v ≠ centre σ)
    (hend : (∀ v w, e v ≠ top w) ∨ ∀ v w, e v ≠ bottom w)
    (hι : ∀ v, m.T.complex.collarVertex (ι v) = e v) {s : Finset (Fin m.T.numVertices)}
    (hs : s ∈ m.T.faces) : s.image ι ∈ m.collarTriangulation.faces := by
  refine m.T.complex.mem_collarProduct.2 ?_
  rw [Finset.image_image, show (m.T.complex.collarVertex : _ → _) ∘ ι = e from funext hι]
  refine mem_collar_self.2 ⟨(m.T.nonempty_of_mem s hs).image e, ?_, fun u v hu hv => ?_,
    fun σ hσ => ?_⟩
  · rw [Finset.image_biUnion]
    simpa [hcar] using hs
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hu
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hv
    exact hend.elim (fun h => h a u ha) fun h => h b v hb
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hσ
    exact absurd ha (hnc a σ)

/-- A simplex of the collar inside an end is a simplex of the surface there. -/
theorem Mark.exists_image_collarEnd_eq (hcar : ∀ v, (e v).carrier = {v})
    (hι : ∀ v, m.T.complex.collarVertex (ι v) = e v)
    {s : Finset (Fin m.collarTriangulation.numVertices)} (hs : s ∈ m.collarTriangulation.faces)
    (hsub : ∀ a ∈ s, a ∈ Set.range ι) : ∃ s₀ ∈ m.T.faces, s₀.image ι = s := by
  refine ⟨m.collarBase s, m.collarBase_mem hs, Finset.ext fun a => ?_⟩
  simp only [Mark.collarBase, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, ⟨_, ⟨b, hb, rfl⟩, hv⟩, rfl⟩
    obtain ⟨w, rfl⟩ := hsub b hb
    rw [hι, hcar, Finset.mem_singleton] at hv
    exact hv ▸ hb
  · intro ha
    obtain ⟨w, rfl⟩ := hsub a ha
    exact ⟨w, ⟨_, ⟨ι w, ha, rfl⟩, by rw [hι, hcar]; exact Finset.mem_singleton_self w⟩, rfl⟩

/-- An end is the slice at its level. -/
theorem Mark.apply_collarEnd {t : Icc (0 : ℝ) 1} (hlev : ∀ v, (e v).level = t)
    (hcar : ∀ v, (e v).carrier = {v}) (hinj : Function.Injective ι)
    (hι : ∀ v, m.T.complex.collarVertex (ι v) = e v) (y : m.T.complex.stdRealization)
    (y' : m.collarTriangulation.complex.stdRealization)
    (hy : ∀ v, (y' : Fin m.collarTriangulation.numVertices → ℝ) (ι v) =
      (y : Fin m.T.numVertices → ℝ) v) :
    m.collarTriangulation.toHomeomorph y' = M.slice t (m.T.toHomeomorph y) := by
  classical
  have hsum1 : ∀ {k : ℕ} {K : AbstractSimplicialComplex (Fin k)} (z : K.stdRealization),
      (∑ i, (z : Fin k → ℝ) i = 1) ∧ ∀ i, 0 ≤ (z : Fin k → ℝ) i := fun z =>
    ⟨(realization_subset_stdSimplex _ z.2).2, (realization_subset_stdSimplex _ z.2).1⟩
  have hout : ∀ a, a ∉ Finset.univ.image ι →
      (y' : Fin m.collarTriangulation.numVertices → ℝ) a = 0 := by
    have h := Finset.sum_add_sum_compl (Finset.univ.image ι)
      (y' : Fin m.collarTriangulation.numVertices → ℝ)
    rw [Finset.sum_image hinj.injOn, Finset.sum_congr rfl fun v _ => hy v] at h
    have h0 : ∑ a ∈ (Finset.univ.image ι)ᶜ,
        (y' : Fin m.collarTriangulation.numVertices → ℝ) a = 0 := by
      have := (hsum1 y).1
      have := (hsum1 y').1
      linarith
    exact fun a ha => (Finset.sum_eq_zero_iff_of_nonneg fun b _ => (hsum1 y').2 b).1 h0 a
      (Finset.mem_compl.2 ha)
  have hy' : (y' : Fin m.collarTriangulation.numVertices → ℝ) =
      ∑ v, (y : Fin m.T.numVertices → ℝ) v • Pi.single (ι v) (1 : ℝ) := by
    funext a
    by_cases ha : a ∈ Finset.univ.image ι
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
      simp [Finset.sum_apply, Pi.single_apply, hinj.eq_iff, hy]
    · have hne : ∀ v, a ≠ ι v := fun v h =>
        ha (h ▸ Finset.mem_image_of_mem ι (Finset.mem_univ v))
      simp [Finset.sum_apply, hout a ha, hne]
  have hcoord : m.T.complex.collarCoord y' = ((t : ℝ), (y : Fin m.T.numVertices → ℝ)) := by
    have hw : ∀ v, m.T.complex.collarCoord ((y : Fin m.T.numVertices → ℝ) v • Pi.single (ι v) 1) =
        (y : Fin m.T.numVertices → ℝ) v • ((t : ℝ), (Pi.single v 1 : Fin m.T.numVertices → ℝ)) := by
      intro v
      rw [map_smul, m.T.complex.collarCoord_single, hι, hlev]
      congr 2
      funext u
      simp [weight, hcar, Pi.single_apply]
    rw [hy', map_sum, Finset.sum_congr rfl fun v _ => hw v]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, ← Finset.sum_mul, (hsum1 y).1]
    · funext u
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  refine congrArg (ofProd (m := 2) (P := Icc (0 : ℝ) 1 × M.M)) (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg Prod.fst hcoord
  · exact congrArg m.T.toHomeomorph (Subtype.ext (congrArg Prod.snd hcoord))

theorem Mark.apply_collarTop (y : m.T.complex.stdRealization)
    (y' : m.collarTriangulation.complex.stdRealization)
    (hy : ∀ v, (y' : Fin m.collarTriangulation.numVertices → ℝ) (m.collarTop v) =
      (y : Fin m.T.numVertices → ℝ) v) :
    m.collarTriangulation.toHomeomorph y' = M.slice ⊤ (m.T.toHomeomorph y) :=
  m.apply_collarEnd (e := top) (t := ⊤) (fun _ => rfl) (fun _ => rfl)
    (m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop).injective
    m.collarVertex_collarTop y y' hy

theorem Mark.apply_collarBottom (y : m.T.complex.stdRealization)
    (y' : m.collarTriangulation.complex.stdRealization)
    (hy : ∀ v, (y' : Fin m.collarTriangulation.numVertices → ℝ) (m.collarBottom v) =
      (y : Fin m.T.numVertices → ℝ) v) :
    m.collarTriangulation.toHomeomorph y' = M.slice ⊥ (m.T.toHomeomorph y) :=
  m.apply_collarEnd (e := bottom) (t := ⊥) (fun _ => rfl) (fun _ => rfl)
    (m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom).injective
    m.collarVertex_collarBottom y y' hy

/-- Every neighbour of an end outside it is a centre, so it comes after it. -/
theorem Mark.collarTop_lt {v : Fin m.T.numVertices}
    {a : Fin m.collarTriangulation.numVertices}
    (h : {m.collarTop v, a} ∈ m.collarTriangulation.faces)
    (ha : a ∉ Set.range m.collarTop) : m.collarTop v < a := by
  refine m.T.complex.collarVertex.lt_iff_lt.1 ?_
  rw [m.collarVertex_collarTop]
  rcases hc : m.T.complex.collarVertex a with w | w | σ
  · exact absurd ⟨w, m.T.complex.collarVertex.injective
      ((m.collarVertex_collarTop w).trans hc.symm)⟩ ha
  · exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_insert_of_mem
      (Finset.mem_singleton_self a), hc⟩) ((mem_collar_self.1 h).2.2.1 v w (Finset.mem_image.2
        ⟨_, Finset.mem_insert_self _ _, m.collarVertex_collarTop v⟩))
  · exact top_lt_centre v σ

theorem Mark.collarBottom_lt {v : Fin m.T.numVertices}
    {a : Fin m.collarTriangulation.numVertices}
    (h : {m.collarBottom v, a} ∈ m.collarTriangulation.faces)
    (ha : a ∉ Set.range m.collarBottom) : m.collarBottom v < a := by
  refine m.T.complex.collarVertex.lt_iff_lt.1 ?_
  rw [m.collarVertex_collarBottom]
  rcases hc : m.T.complex.collarVertex a with w | w | σ
  · exact absurd (Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _,
      m.collarVertex_collarBottom v⟩) ((mem_collar_self.1 h).2.2.1 w v (Finset.mem_image.2
        ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a), hc⟩))
  · exact absurd ⟨w, m.T.complex.collarVertex.injective
      ((m.collarVertex_collarBottom w).trans hc.symm)⟩ ha
  · exact bottom_lt_centre v σ

/-- The collar has two vertices for each vertex of the surface and one for each simplex. -/
theorem Mark.numVertices_collarTriangulation :
    m.collarTriangulation.numVertices =
      m.T.numVertices + (m.T.numVertices + m.T.complex.faces.ncard) := by
  classical
  set C := (Finset.univ : Finset {σ : Finset (Fin m.T.numVertices) // σ.Nonempty}).filter
    fun σ => σ.1 ∈ m.T.faces with hC
  have hsplit : m.T.complex.collarVertices = Finset.univ.image top ∪
      (Finset.univ.image bottom ∪ C.image centre) := by
    ext a
    rw [m.T.complex.mem_collarVertices]
    rcases a with v | v | σ
    · simpa using m.T.singleton_mem v
    · simpa using m.T.singleton_mem v
    · simp [hC]
  have hcard : C.card = m.T.complex.faces.ncard := by
    rw [← Finset.card_image_of_injective C Subtype.val_injective, ← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [Finset.coe_image, Set.mem_image, hC, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨σ, hσ, h⟩ => h ▸ hσ, fun hs => ⟨⟨s, m.T.nonempty_of_mem s hs⟩, hs, rfl⟩⟩
  show m.T.complex.collarVertices.card = _
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ top_injective,
    Finset.card_image_of_injective _ bottom_injective,
    Finset.card_image_of_injective _ centre_injective, Finset.card_fin, hcard]
  · simp [Finset.disjoint_left]
  · simp [Finset.disjoint_left]

end HQFT.StateSum

end
