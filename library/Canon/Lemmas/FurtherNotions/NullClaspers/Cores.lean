/-
Null claspers and the cores of their solid tori.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.NullLoop

/-!
# The cores of the solid tori of a null clasper

Surgery on a clasper is surgery along two solid tori for each edge.  The core of a solid torus at a
leaf is homotopic to the circle round the hole of the leaf, and the one at a node contracts in the
chart of the node.  So a clasper is null for a knot exactly when the cores of its solid tori are
null-homologous in the complement of the knot.

## Main results

* `FurtherNotions.NullClaspers.isNullClasper_iff_core`: the statement.
-/

open Set Clasper FundamentalGroup TopologicalSpace
open StatementNotions.NullType
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions.NullClaspers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {X : Opens M}

/-- The core of the solid torus at a leaf is homotopic to the circle round the hole of the leaf. -/
theorem homotopic_core_leaf (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {l : Fin nl}
    (hX : ∀ p ∈ leafDomain, χ (Sum.inl l) p ∈ X) {c c' : C(Circle, X)}
    (hc : ∀ z : Circle, (c z : M) = χ (Sum.inl l) (stdTube ((z : ℂ).arg, 0)))
    (hc' : ∀ t : ℝ, (c' (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t)) : c.Homotopic c' := by
  have hχ := (h.1 (Sum.inl l)).continuousOn
  have hw : ∀ u : I, ‖(-(u : ℝ) : ℂ)‖ ≤ 2 := fun u => by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg u.2.1]
    linarith [u.2.2]
  have h1 : ∀ p : I × Circle, stdTube ((p.2 : ℂ).arg, (-(p.1 : ℝ) : ℂ)) ∈ leafDomain := fun p =>
    (stdTube_mem_leafDomain_of_norm_le_two _ (hw p.1)).1
  have h2 : ∀ p : I × Circle, leafSlide p.1 p.2 ∈ leafDomain := fun p =>
    leafSlide_mem_leafDomain p.1.2.1 p.1.2.2 p.2
  let F₁ : C(I × Circle, X) := ⟨fun p => ⟨_, hX _ (h1 p)⟩, (hχ.comp_continuous
    (continuous_stdTube_arg continuous_snd (by fun_prop)) h1).subtype_mk _⟩
  let F₂ : C(I × Circle, X) := ⟨fun p => ⟨_, hX _ (h2 p)⟩, (hχ.comp_continuous
    (continuous_leafSlide.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) h2).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans (g := F₁.comp ⟨fun z => (1, z), by fun_prop⟩)
    ⟨⟨F₁, fun z => Subtype.ext ?_, fun z => rfl⟩⟩
    ⟨⟨F₂, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · simp [F₁, hc]
  · simp [F₁, F₂, leafSlide_zero]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp [F₂, leafSlide_one, hc']

/-- The core of a solid torus at a node contracts in the chart of the node. -/
theorem nullhomotopic_core_node (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn}
    (hX : ∀ p ∈ nodeDomain, χ (Sum.inr (Sum.inr v)) p ∈ X) {k : Fin 3} {c : C(Circle, X)}
    (hc : ∀ z : Circle, (c z : M) =
      χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube ((z : ℂ).arg, 0)))) : c.Nullhomotopic := by
  have h1 : ∀ p : I × Circle,
      (1 - (p.1 : ℝ)) • slotRot k (stdTube ((p.2 : ℂ).arg, 0)) ∈ nodeDomain := fun p =>
    smul_mem_nodeDomain (slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr (v, k))) _ (by simp)) (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1])
  let F : C(I × Circle, X) := ⟨fun p => ⟨_, hX _ (h1 p)⟩,
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((contDiff_slotRot k).continuous.comp
          (continuous_stdTube_arg continuous_snd continuous_const))) h1).subtype_mk _⟩
  refine ⟨F (1, 1), ⟨F, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · simp [F, hc]
  · simp [F]

/-- **Null claspers by the cores of their solid tori**: an allowable clasper with a node is null for
a knot exactly when the cores of its solid tori are null-homologous in the complement of the
knot. -/
theorem isNullClasper_iff_core [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    {G : GraphClasper o K.carrier} (ha : G.IsAllowable) (hn : 0 < G.numNodes) {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    G.IsNullClasper K ↔ ∀ (x : Fin G.numEdges × Bool) (c : C(Circle, K.complement)),
      (∀ z : Circle, (c z : M) = κ x ((z : ℂ).arg, 0)) → IsNullLoop c := by
  obtain ⟨ends, twist, χ, h, -, hκχ⟩ := hκ
  have hX : ∀ (l : Fin G.numLeaves), ∀ p ∈ leafDomain, χ (Sum.inl l) p ∈ K.complement :=
    fun l p hp => (K.mem_complement _).2 fun i t e =>
      h.2.2.2.2.2.2.2.1 l p hp (mem_iUnion.2 ⟨i, t, e⟩)
  refine ⟨fun hG x c hc => ?_, fun hc => isNullClasper_of_isAtlas ha hn h fun l c' hc' => ?_⟩
  · obtain ⟨y, rfl⟩ := ends.surjective x
    have hc1 : ∀ z : Circle, (c z : M) =
        χ (endConstituent y) (slotRot (endSlot y) (stdTube ((z : ℂ).arg, 0))) := fun z =>
      (hc z).trans (hκχ y _ 0 (by simp))
    rcases y with l | d | ⟨v, k⟩
    · obtain ⟨c', hc'⟩ := exists_leafLoop h l
      refine IsNullLoop.of_homotopic (fun x g hg => mem_commutator_of_isNullClasper hG h l
        (ContinuousMap.id _) (fun t y hy => Subtype.ext ((hc' t).trans hy.symm)) hg)
        (homotopic_core_leaf h (hX l) (fun z => ?_) hc').symm
      exact (hc1 z).trans (congrArg _ (slotRot_zero_apply _))
    · exact (ha.1 ▸ d).elim0
    · exact isNullLoop_of_nullhomotopic (nullhomotopic_core_node h
        (fun p hp => (K.mem_complement _).2 fun i t e =>
          h.2.2.2.2.2.2.2.2.1 v p hp (mem_iUnion.2 ⟨i, t, e⟩)) hc1)
  · have h1 : ∀ z : Circle, stdTube ((z : ℂ).arg, 0) ∈ leafDomain := fun z =>
      (stdTube_mem_leafDomain_of_norm_le_two _ (by simp)).1
    let c : C(Circle, K.complement) := ⟨fun z => ⟨_, hX l _ (h1 z)⟩,
      ((h.1 (Sum.inl l)).continuousOn.comp_continuous
        (continuous_stdTube_arg continuous_id continuous_const) h1).subtype_mk _⟩
    refine (hc (ends (Sum.inl l)) c fun z => ?_).of_homotopic
      (homotopic_core_leaf h (hX l) (fun _ => rfl) hc')
    exact ((hκχ (Sum.inl l) _ 0 (by simp)).trans (congrArg _ (slotRot_zero_apply _))).symm

end FurtherNotions.NullClaspers

end
