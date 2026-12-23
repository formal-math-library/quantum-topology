/-
Values of graphs coloured by the elements of a group.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Value.Convex
import Canon.Lemmas.StringNet.PointedSkelBlock
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Values of graphs coloured by the elements of a group

In the pointed category of a group the edges of a coloured graph carry elements of the group and
its vertices scalars. When the pivotal isomorphisms have the scalar one, the value of a graph in a
piece of a disc is the product of the scalars of its vertices there.

## Main definitions

* `FurtherNotions.GroupNets.weight`: the product of the scalars of the vertices in a set.

## Main results

* `FurtherNotions.GroupNets.value_eq_weight`: the value is this product.
* `FurtherNotions.GroupNets.sum_mul_weight_eq_zero`: when the values in a disc of graphs that agree
  outside it add up to zero with some coefficients, so do the products of all their scalars.
-/

universe w u s

namespace FurtherNotions.GroupNets

open CategoryTheory MonoidalCategory Set TensorCat
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

variable {k : Type w} [Field k] {A : Type u} [Group A]

/-- Splitting a concatenation has the scalar one. -/
theorem appIso_inv_val {ι : Type*} (B : ι → PointedSkel k A) (l l' : List ι) :
    (Autonomous.appIso B l l').inv.1 = 1 := by
  have h := congrArg Subtype.val (Autonomous.appIso B l l').hom_inv_id
  rwa [PointedSkel.comp_val, StringNet.appIso_hom_val, one_mul] at h

/-- Inserting a morphism keeps its scalar. -/
theorem insertLine_val (l r : List (PointedSkel k A × Bool)) {m : List (PointedSkel k A × Bool)}
    (f : 𝟙_ (PointedSkel k A) ⟶ lineObj m) : (insertLine l r f).1 = f.1 := by
  simp [insertLine, StringNet.appIso_hom_val, appIso_inv_val]

/-- Applying a morphism keeps its scalar. -/
theorem removeLine_val (l r : List (PointedSkel k A × Bool)) {m : List (PointedSkel k A × Bool)}
    (f : lineObj m ⟶ 𝟙_ (PointedSkel k A)) : (removeLine l r f).1 = f.1 := by
  simp [removeLine, StringNet.appIso_hom_val, appIso_inv_val]

/-- The product of the scalars of the vertices of a graph that lie in a set. -/
noncomputable def weight {S : Type s} (G : GraphData (PointedSkel k A) S) (K : Set S) : k :=
  ∏ᶠ v ∈ G.vertex ⁻¹' K, (G.vertexColour v).1

/-- The weight of two disjoint sets is the product of their weights. -/
theorem weight_union {S : Type s} (G : GraphData (PointedSkel k A) S) {K K' : Set S}
    (h : Disjoint (G.vertex ⁻¹' K) (G.vertex ⁻¹' K')) :
    weight G (K ∪ K') = weight G K * weight G K' :=
  finprod_mem_union h (toFinite _) (toFinite _)

/-- Graphs that agree outside a set have the same weight there. -/
theorem weight_compl_eq {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
    {G G' : ColouredGraph (PointedSkel k A) σ U} {K : Set S}
    (h : G.AgreeOutside G'.toGraphData K) :
    weight G.toGraphData Kᶜ = weight G'.toGraphData Kᶜ := by
  choose f hf he hc _ using h.1.2
  rw [weight, weight, ← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem]
  refine finprod_eq_of_bijective (fun v => ⟨f v v.2, by rw [mem_preimage, hf]; exact v.2⟩)
    ⟨fun v w e => ?_, fun w => ?_⟩ fun v => ?_
  · exact Subtype.ext (G.vertex_injective
      ((hf _ _).symm.trans ((congrArg (G'.vertex ·.1) e).trans (hf _ _))))
  · obtain ⟨v, hv, -⟩ := h.2.2 w w.2
    exact ⟨⟨v, by rw [mem_preimage, hv]; exact w.2⟩,
      Subtype.ext (G'.vertex_injective ((hf _ _).trans hv))⟩
  · simpa using congrArg Subtype.val (hc v v.2)

section Pivotal

variable [PivotalCategoryB (PointedSkel k A)]
  (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)

include hp

omit [Group A] [PivotalCategoryB (PointedSkel k A)] hp in
/-- A composition of morphisms with the scalar one has the scalar one. -/
theorem comp_val_eq_one {X Y Z : PointedSkel k A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.1 = 1)
    (hg : g.1 = 1) : (f ≫ g).1 = 1 := by
  rw [PointedSkel.comp_val, hf, hg, one_mul]

/-- Coevaluations have the scalar one. -/
theorem turnOn_val : ∀ a : PointedSkel k A × Bool, (turnOn a).1 = 1
  | (X, true) => comp_val_eq_one (by simp) (PointedSkel.rightUnitor_inv_val (Xᘁ : PointedSkel k A))
  | (X, false) => comp_val_eq_one (by simp) (comp_val_eq_one (by
    simpa [hp] using PointedSkel.pivotalIso_hom_val_mul_inv_val X)
    (PointedSkel.rightUnitor_inv_val X))

/-- Evaluations have the scalar one. -/
theorem turnOff_val : ∀ a : PointedSkel k A × Bool, (turnOff a).1 = 1
  | (X, true) =>
    comp_val_eq_one (PointedSkel.rightUnitor_hom_val (Xᘁ : PointedSkel k A)) (by simp [hp])
  | (X, false) => comp_val_eq_one (PointedSkel.rightUnitor_hom_val X) (by simp)

/-- Evaluations along a cut have the scalar one. -/
theorem contractLines_val : ∀ X U W : List (PointedSkel k A × Bool), (contractLines X U W).1 = 1
  | [], U, W => by simp [contractLines]
  | a :: X, U, W => by
    simp [contractLines, contractLines_val X, removeLine_val, turnOff_val hp]

/-- Rotation keeps the scalar. -/
theorem rotateLine_val (a : PointedSkel k A × Bool) (L : List (PointedSkel k A × Bool))
    (f : 𝟙_ (PointedSkel k A) ⟶ lineObj (a :: L)) : (rotateLine a L f).1 = f.1 := by
  simp only [rotateLine, PointedSkel.comp_val, turnOn_val hp, removeLine_val, turnOff_val hp,
    insertLine_val, PointedSkel.eqToHom_val, one_mul, mul_one]

/-- Composition along a cut multiplies the scalars. -/
theorem glueLines_val (U X W : List (PointedSkel k A × Bool))
    (f : 𝟙_ (PointedSkel k A) ⟶ lineObj (U ++ X))
    (g : 𝟙_ (PointedSkel k A) ⟶ lineObj (oppositeLine X ++ W)) :
    (glueLines U X W f g).1 = f.1 * g.1 := by
  simp only [glueLines, PointedSkel.comp_val, contractLines_val hp, insertLine_val,
    PointedSkel.eqToHom_val, one_mul, mul_one]

variable {S : Type s}

/-- The value of a graph in a piece of a disc is its weight there, and its vertices in the piece
lie inside it. -/
theorem value_eq_weight {G : GraphData (PointedSkel k A) S} {h : ℂ → S} (hh : InjOn h unitSquare)
    {Q : Set ℂ} {L : List (Leg (PointedSkel k A))} {c : 𝟙_ (PointedSkel k A) ⟶ legsObj L}
    (hv : HasValue G h Q L c) (hQ : Q ⊆ unitSquare) :
    c.1 = weight G (h '' Q) ∧ ∀ v, G.vertex v ∈ h '' Q → ∃ x ∈ interior Q, G.vertex v = h x := by
  have hno : ∀ {Q : Set ℂ} {a : k}, Disjoint (range G.vertex) (h '' Q) → a = 1 →
      a = weight G (h '' Q) ∧ ∀ v, G.vertex v ∈ h '' Q → ∃ x ∈ interior Q, G.vertex v = h x := by
    rintro Q a hd rfl
    have hn : ∀ v, G.vertex v ∉ h '' Q := fun v hv => disjoint_left.1 hd ⟨v, rfl⟩ hv
    exact ⟨(finprod_mem_eq_one_of_forall_eq_one fun v hv => absurd hv (hn v)).symm,
      fun v hv => absurd hv (hn v)⟩
  induction hv with
  | empty hd => exact hno (hd.mono_left subset_union_left) rfl
  | strand e p m q φ χ _ _ _ _ _ _ _ _ _ _ _ _ hd => exact hno hd (turnOn_val hp _)
  | rotate _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hQ
    exact ⟨by rw [PointedSkel.comp_val, rotateLine_val hp, PointedSkel.eqToHom_val, mul_one, h₁],
      h₂⟩
  | @vertex Q L v m he hs =>
    obtain ⟨hm, -, -, hv, -, hw, -⟩ := hs
    refine ⟨?_, fun w h' => ⟨m, hm, by rw [hw w h', hv]⟩⟩
    have hf : G.vertex ⁻¹' (h '' Q) = {v} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨m, interior_subset hm, hv.symm⟩, hw⟩
    rw [weight, hf, finprod_mem_singleton, PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  | @cut Q n b U X W L₁ L₂ c₁ c₂ _ _ hn _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, i₁⟩ := ih₁ (inter_subset_left.trans hQ)
    obtain ⟨e₂, i₂⟩ := ih₂ (inter_subset_left.trans hQ)
    have hQ₁₂ : h '' Q = h '' (Q ∩ {z | (starRingEnd ℂ n * z).re ≤ b}) ∪
        h '' (Q ∩ {z | b ≤ (starRingEnd ℂ n * z).re}) := by
      rw [← image_union, ← inter_union_distrib_left]
      exact congrArg _ (inter_eq_self_of_subset_left fun z _ => le_total _ b).symm
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [PointedSkel.comp_val, glueLines_val hp, PointedSkel.eqToHom_val, mul_one]
      rw [e₁, e₂, hQ₁₂, weight_union]
      refine disjoint_left.2 fun v h₁ ⟨y, hy, ey⟩ => ?_
      obtain ⟨x, hx, ex⟩ := i₁ v h₁
      obtain rfl := hh (hQ hy.1) (hQ (interior_subset hx).1) (ey.trans ex)
      have := interior_mono inter_subset_right hx
      rw [BordismPresentation.StringNets.interior_lowerSide hn] at this
      exact (show (starRingEnd ℂ n * y).re < b from this).not_ge hy.2
    · rcases hQ₁₂ ▸ hv with hv | hv
      · exact (i₁ v hv).imp fun x hx => ⟨interior_mono inter_subset_left hx.1, hx.2⟩
      · exact (i₂ v hv).imp fun x hx => ⟨interior_mono inter_subset_left hx.1, hx.2⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- When the values in a disc of graphs that agree outside it add up to zero with some coefficients,
so do their weights in the whole surface. -/
theorem sum_mul_weight_eq_zero {n : ℕ} {x : Fin n → k}
    {G : Fin n → ColouredGraph (PointedSkel k A) σ U} {L : List (Leg (PointedSkel k A))} {h : ℂ → S}
    {y : Fin n → (𝟙_ (PointedSkel k A) ⟶ legsObj L)} (hh : InjOn h unitSquare)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (hv : ∑ i, x i • y i = 0) : ∑ i, x i * weight (G i).toGraphData univ = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · simp
  have hsplit : ∀ i, weight (G i).toGraphData univ =
      (y i).1 * weight (G i₀).toGraphData (h '' unitSquare)ᶜ := fun i => by
    rw [← weight_compl_eq (ha i i₀), (value_eq_weight hp hh (hy i) subset_rfl).1, ← weight_union,
      union_compl_self]
    exact disjoint_compl_right.preimage _
  have hsum : ∑ i, x i * (y i).1 = 0 := (map_sum (Submodule.subtype _) _ _).symm.trans
    (congrArg Subtype.val hv)
  simp_rw [hsplit, ← mul_assoc, ← Finset.sum_mul, hsum, zero_mul]

end Pivotal

end FurtherNotions.GroupNets
