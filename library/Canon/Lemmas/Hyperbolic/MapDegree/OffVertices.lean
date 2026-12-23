/-
A glued space without its vertices.
-/
import Canon.Lemmas.Topology.SimplexVertices
import Canon.Lemmas.Triangulation.OrderedGluingSpace

/-!
# A glued space without its vertices

The points of the space of an ordered gluing that are not vertices form an open set. A map is
continuous there when its restrictions to the tetrahedra without their corners are, also with
parameters.

## Main definitions and results

* `OrderedGluing.offVertices`
* `OrderedGluing.continuousOn_offVertices_iff`
-/

open Set Topology

namespace OrderedGluing

variable {K : OrderedGluing}

/-- The points of a glued space that are not vertices. -/
def offVertices (K : OrderedGluing) : Set K.Space :=
  {x | ∀ t i, x ≠ K.toSpace t (stdSimplex.vertex i)}

/-- A point of a tetrahedron is a vertex of the glued space only at a corner. -/
theorem toSpace_mem_offVertices_iff {t : Fin K.numTet} {u : stdSimplex ℝ (Fin 4)} :
    K.toSpace t u ∈ K.offVertices ↔ ∀ i, u ≠ stdSimplex.vertex i := by
  refine ⟨fun h i e => h t i (e ▸ rfl), fun h t' i e => ?_⟩
  obtain ⟨φ, -, e'⟩ := toSpace_eq_toSpace_iff_exists_isTransfer.1 e.symm
  exact h (φ i) (e'.trans (stdSimplex.map_vertex φ i))

/-- Glued points are the same point of glued triangles. -/
theorem GlueStep.exists_face {a b : Fin K.numTet × stdSimplex ℝ (Fin 4)} (h : K.GlueStep a b) :
    ∃ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)), a.2 = stdSimplex.map i.succAbove x ∧
      b = ((K.partner (a.1, i)).1, stdSimplex.map (K.partner (a.1, i)).2.succAbove x) := by
  obtain ⟨i, hi, hb, hj⟩ := h
  have key (x : stdSimplex ℝ (Fin 3)) (k : Fin 4) (y : stdSimplex ℝ (Fin 4))
      (h : ∀ j, y (k.succAbove j) = x j) : y = stdSimplex.map k.succAbove x := by
    have h' (j : Fin 3) : stdSimplex.map k.succAbove x (k.succAbove j) = y (k.succAbove j) :=
      (stdSimplex.map_apply_of_injOn (s := univ) Fin.succAbove_right_injective.injOn
        (subset_univ _) (mem_univ j)).trans (h j).symm
    have e := (stdSimplex.sum_eq_one y).trans
      (stdSimplex.sum_eq_one (stdSimplex.map k.succAbove x)).symm
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k] at e
    simp only [h', add_left_inj] at e
    exact Subtype.ext (funext (Fin.forall_iff_succAbove k |>.2 ⟨e, fun j => (h' j).symm⟩))
  have hs : ∑ j, a.2 (i.succAbove j) = 1 := by
    rw [← stdSimplex.sum_eq_one a.2, Fin.sum_univ_succAbove _ i, show a.2 i = 0 from hi, zero_add]
  refine ⟨i, ⟨fun j => a.2 (i.succAbove j), fun j => a.2.2.1 _, hs⟩, key _ i _ fun j => rfl, ?_⟩
  exact Prod.ext hb (key _ _ _ hj)

/-- A function of the points of the tetrahedra that agrees on glued triangles without their corners
is a function on the glued space without its vertices. -/
theorem eq_of_toSpace_eq {α : Type*} {P : Fin K.numTet → stdSimplex ℝ (Fin 4) → α}
    (hP : ∀ (a : Fin K.numTet × Fin 4) (x : stdSimplex ℝ (Fin 3)),
      (∀ j, x ≠ stdSimplex.vertex j) → P a.1 (stdSimplex.map a.2.succAbove x) =
        P (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x))
    {t t' : Fin K.numTet} {u u' : stdSimplex ℝ (Fin 4)} (h : K.toSpace t u = K.toSpace t' u')
    (hu : ∀ i, u ≠ stdSimplex.vertex i) : P t u = P t' u' := by
  have key (b) (hb : Relation.ReflTransGen K.GlueStep (t, u) b) : P t u = P b.1 b.2 := by
    induction hb with
    | refl => rfl
    | @tail b c hb hstep ih =>
      obtain ⟨t₁, u₁⟩ := b
      obtain ⟨i, x, hx, rfl⟩ := hstep.exists_face
      have h₁ := toSpace_mem_offVertices_iff.1
        ((toSpace_eq_toSpace_iff.2 hb) ▸ toSpace_mem_offVertices_iff.2 hu)
      refine ih.trans ?_
      dsimp only at hx h₁ ⊢
      rw [hx]
      refine hP (t₁, i) x fun j hj => ?_
      rw [hx, hj, stdSimplex.map_vertex] at h₁
      exact h₁ _ rfl
  exact key _ (toSpace_eq_toSpace_iff.1 h)

/-- They form an open set. -/
theorem isOpen_offVertices : IsOpen K.offVertices := by
  simp only [offVertices, ofPred_forall]
  exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun i => isOpen_ne

/-- **Continuity away from the vertices** is continuity on each tetrahedron without its corners. -/
theorem continuousOn_offVertices_iff {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {F : Z × K.Space → Y} : ContinuousOn F (univ ×ˢ K.offVertices) ↔
      ∀ t, ContinuousOn (fun q : Z × stdSimplex ℝ (Fin 4) => F (q.1, K.toSpace t q.2))
        {q | ∀ i, q.2 ≠ stdSimplex.vertex i} := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  constructor
  · intro h t
    exact h.comp (continuous_fst.prodMk ((continuous_quot_mk.comp
      (Continuous.prodMk_right t)).comp continuous_snd)).continuousOn
      fun q hq => ⟨mem_univ _, toSpace_mem_offVertices_iff.2 hq⟩
  · intro h
    have hc : Continuous (Quot.mk K.GlueStep : _ → K.Space) := continuous_quot_mk
    have hp := (isProperMap_id (X := Z)).prodMap (Continuous.isProperMap (Y := K.Space) hc)
    have hq : IsQuotientMap (Prod.map id (Quot.mk K.GlueStep) : Z × _ → Z × K.Space) :=
      hp.isClosedMap.isQuotientMap hp.continuous
        (Function.surjective_id.prodMap Quot.mk_surjective)
    have ho : IsOpen (univ ×ˢ K.offVertices : Set (Z × K.Space)) :=
      isOpen_univ.prod isOpen_offVertices
    refine continuousOn_iff_continuous_domRestrict.2
      ((hq.restrictPreimage_isOpen ho).continuous_iff.2 ?_)
    refine continuous_iff_continuousAt.2 fun ⟨⟨z, t, u⟩, hu⟩ => ?_
    have h1 : ContinuousAt (fun q : Z × stdSimplex ℝ (Fin 4) => F (q.1, K.toSpace t q.2)) (z, u) :=
      (h t).continuousAt ((stdSimplex.isOpen_ne_vertex.preimage continuous_snd).mem_nhds
        (toSpace_mem_offVertices_iff.1 hu.2))
    have h2 : ContinuousAt (fun q : Z × Fin K.numTet × stdSimplex ℝ (Fin 4) =>
        F (q.1, K.toSpace q.2.1 q.2.2)) (z, t, u) := by
      refine (ContinuousAt.comp (x := (z, t, u))
        (f := fun q : Z × Fin K.numTet × stdSimplex ℝ (Fin 4) => (q.1, q.2.2)) h1
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt).congr ?_
      filter_upwards [((isOpen_discrete {t}).preimage
        (continuous_fst.comp continuous_snd)).mem_nhds rfl] with q hq
      rw [show q.2.1 = t from hq]
      rfl
    exact ContinuousAt.comp (f := Subtype.val) (x := ⟨(z, t, u), hu⟩) h2
      continuous_subtype_val.continuousAt

end OrderedGluing
