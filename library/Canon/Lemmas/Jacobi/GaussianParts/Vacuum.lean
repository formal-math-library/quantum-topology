import Canon.Lemmas.Jacobi.GaussianParts.FirstStage
import Canon.Lemmas.Jacobi.GaussianParts.SumGlue
import Canon.Lemmas.Jacobi.SplitSum

/-!
# Splitting off the components without legs of the first stage

For a diagram on the barred and plain colours, all of whose legs lie on vertices, the pairing of
the two stages without condition is the sum, over the ways of splitting the components in two
parts, of the pairing of the first part in the first stage alone times the pairing, with the
condition, of the second part: for each pairing the first part consists of the components that
lose all their legs in the first stage.

## Main definitions and results

* `Jacobi.GaussianParts.vacuumSplit`: the bilinear map of the two parts.
* `Jacobi.GaussianParts.strutPairing_eq_splitSum`: the identity.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

section colouring

variable {q : ℕ} (D : TangleDiagram (Colour q))

open Classical in
/-- Whether a vertex is joined to a free leg after gluing along a pairing. -/
def vacVertex (m : LegPairs D.L) (v : D.V) : Fin 2 :=
  if ∃ l, (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).Linked (Sum.inl v) (Sum.inr l)
  then 1 else 0

/-- The colouring, for a diagram all of whose legs lie on vertices, of the components that lose all
their legs by `0` and of the others by `1`. -/
def vacColour (hD : D.graph.LegsOnVertices) (m : LegPairs D.L) : D.V ⊕ D.L → Fin 2 :=
  Sum.elim (vacVertex D m) fun l => vacVertex D m (hD l).choose.1

/-- A leg has the colour of the vertex on which it lies. -/
theorem vacColour_inr (hD : D.graph.LegsOnVertices) (m : LegPairs D.L) {l : D.L}
    {x : D.V × Fin 3} (h : D.graph.pair (Sum.inr l) = Sum.inl x) :
    vacColour D hD m (Sum.inr l) = vacVertex D m x.1 :=
  congrArg (fun y : D.V × Fin 3 => vacVertex D m y.1)
    (Sum.inl_injective ((hD l).choose_spec.symm.trans h))

open Classical in
/-- Linked vertices are vacuum vertices together. -/
theorem vacVertex_congr (m : LegPairs D.L) {v w : D.V}
    (h : (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).Linked (Sum.inl v) (Sum.inl w)) :
    vacVertex D m v = vacVertex D m w := by
  unfold vacVertex
  have hiff : (∃ l, (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).Linked
      (Sum.inl v) (Sum.inr l)) ↔ ∃ l, (D.graph.glue m.1
        (D.graph.glueValid_of_involutive m.2)).Linked (Sum.inl w) (Sum.inr l) :=
    ⟨fun ⟨l, hl⟩ => ⟨l, h.symm.trans hl⟩, fun ⟨l, hl⟩ => ⟨l, h.trans hl⟩⟩
  exact if_congr hiff rfl rfl

/-- Marking the vacuum part colours whole components. -/
theorem isNodeColoring_vacColour (hD : D.graph.LegsOnVertices) (m : LegPairs D.L) :
    D.IsNodeColoring (vacColour D hD m) := by
  intro x
  rcases x with ⟨v, i⟩ | l
  · rcases hp : D.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l
    · refine vacVertex_congr D m ?_
      have h := (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).linked_pair
        (Sum.inl (v, i))
      rw [glue_pair_of_pair_inl D.graph m.1 _ hp] at h
      exact h.symm
    · have h : D.graph.pair (Sum.inr l) = Sum.inl (v, i) := by rw [← hp, D.graph.pair_pair]
      exact vacColour_inr D hD m h
  · obtain ⟨⟨v, i⟩, h⟩ := hD l
    rw [h]
    exact (vacColour_inr D hD m h).symm

/-- The two colours of a colouring with two colours give the whole set. -/
def colourEquiv {X : Type*} (c : X → Fin 2) : {x // c x = 0} ⊕ {x // c x = 1} ≃ X where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if h : c x = 0 then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, Fin.eq_one_of_ne_zero _ h⟩
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp [hx]
  right_inv x := by by_cases h : c x = 0 <;> simp [h]

/-- The vertices of the two parts are the vertices of the diagram. -/
def partVertexEquiv (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) :
    (D.part c hc 0).V ⊕ (D.part c hc 1).V ≃ D.V :=
  colourEquiv fun v => c (Sum.inl v)

/-- The legs of the two parts are the legs of the diagram. -/
def partLegEquiv (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) :
    (D.part c hc 0).L ⊕ (D.part c hc 1).L ≃ D.L :=
  colourEquiv fun l => c (Sum.inr l)

/-- The graph of a diagram is the disjoint union of the graphs of its two parts. -/
theorem graph_eq_sum_parts (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) :
    D.graph = ((D.part c hc 0).graph.sum (D.part c hc 1).graph).map
      (halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc)) := by
  have key : ∀ z, D.graph.pair (halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc) z) =
      halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc)
        (((D.part c hc 0).graph.sum (D.part c hc 1).graph).pair z) := by
    intro z
    obtain ⟨a | b, rfl⟩ := (sumEquiv _ _ _ _).surjective z
    · rw [sum_pair_inl]
      have e : ∀ a', halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc)
          (sumEquiv (D.part c hc 0).V (D.part c hc 1).V (D.part c hc 0).L (D.part c hc 1).L
            (Sum.inl a')) = D.partIncl (fun x => c x = 0) a' := by
        rintro (⟨w, j⟩ | m) <;> rfl
      rw [e, e]
      exact (D.partIncl_restrictGraph_pair _ (hc.isPart 0) a).symm
    · rw [sum_pair_inr]
      have e : ∀ b', halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc)
          (sumEquiv (D.part c hc 0).V (D.part c hc 1).V (D.part c hc 0).L (D.part c hc 1).L
            (Sum.inr b')) = D.partIncl (fun x => c x = 1) b' := by
        rintro (⟨w, j⟩ | m) <;> rfl
      rw [e, e]
      exact (D.partIncl_restrictGraph_pair _ (hc.isPart 1) b).symm
  ext x
  obtain ⟨z, rfl⟩ := (halfEdgeEquiv (partVertexEquiv D c hc) (partLegEquiv D c hc)).surjective x
  rw [key, map_pair_apply]

/-- Parts keep their legs on vertices. -/
theorem legsOnVertices_part (hD : D.graph.LegsOnVertices) (c : D.V ⊕ D.L → Fin 2)
    (hc : D.IsNodeColoring c) (i : Fin 2) : (D.part c hc i).graph.LegsOnVertices := by
  intro l
  obtain ⟨q, hq⟩ := hD l.1
  have h := D.partIncl_restrictGraph_pair (fun x => c x = i) (hc.isPart i) (Sum.inr l)
  rcases hz : (D.restrictGraph _ (hc.isPart i)).pair (Sum.inr l) with z | l'
  · exact ⟨z, hz⟩
  · rw [hz] at h
    exact absurd (h.trans hq) Sum.inr_ne_inl

/-- A leg in a part keeps its colour. -/
theorem site_part (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) (i : Fin 2)
    (l : (D.part c hc i).L) : (D.part c hc i).site l = D.site l.1 := by
  refine (D.part c hc i).site_eq_of_mem (List.mem_filterMap.mpr ⟨l.1, D.mem_legs_site l.1, ?_⟩)
  exact dif_pos l.2

/-- The pairing of the legs of a diagram given by pairings of the legs of its two parts. -/
def partsPairs (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m₀ : LegPairs (D.part c hc 0).L) (m₁ : LegPairs (D.part c hc 1).L) : LegPairs D.L :=
  ⟨fun l => partLegEquiv D c hc ((sumPairs m₀ m₁).1 ((partLegEquiv D c hc).symm l)),
    fun l => by simp [(sumPairs m₀ m₁).2]⟩

/-- The pairing of two parts acts as the two pairings. -/
theorem partsPairs_apply (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m₀ : LegPairs (D.part c hc 0).L) (m₁ : LegPairs (D.part c hc 1).L) (x) :
    (partsPairs D c hc m₀ m₁).1 (partLegEquiv D c hc x) =
      partLegEquiv D c hc ((sumPairs m₀ m₁).1 x) := by
  simp [partsPairs]

/-- The glued diagram is the disjoint union of the glued parts. -/
theorem glue_partsPairs (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m₀ : LegPairs (D.part c hc 0).L) (m₁ : LegPairs (D.part c hc 1).L) :
    ∃ g : {x // m₀.1 x = x} ⊕ {y // m₁.1 y = y} ≃
        {l // (partsPairs D c hc m₀ m₁).1 l = l},
      D.graph.glue (partsPairs D c hc m₀ m₁).1
          (D.graph.glueValid_of_involutive (partsPairs D c hc m₀ m₁).2) =
        (((D.part c hc 0).graph.glue m₀.1 (glueValid_of_involutive _ m₀.2)).sum
          ((D.part c hc 1).graph.glue m₁.1 (glueValid_of_involutive _ m₁.2))).map
            (halfEdgeEquiv (partVertexEquiv D c hc) g) := by
  have hgg := partsPairs_apply D c hc m₀ m₁
  refine ⟨(sumPairsFixed m₀ m₁).trans
    ((partLegEquiv D c hc).subtypeEquiv (fixed_iff_of_comm _ hgg)), ?_⟩
  have hG := graph_eq_sum_parts D c hc
  have h1 := glue_map_sumCongr (m' := (partsPairs D c hc m₀ m₁).1)
    (m := (sumPairs m₀ m₁).1) (partVertexEquiv D c hc) (partLegEquiv D c hc) hgg
    ((D.part c hc 0).graph.sum (D.part c hc 1).graph)
    (glueValid_of_involutive _ (sumPairs m₀ m₁).2)
    (glueValid_of_involutive _ (partsPairs D c hc m₀ m₁).2)
  rw [glue_congr hG _ (glueValid_of_involutive _ (partsPairs D c hc m₀ m₁).2)]
  refine h1.trans ?_
  rw [glue_sumPairs, map_map]
  refine congrArg (fun e => Diagram.map e _) ?_
  ext x
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A pairing gives the colouring of two parts exactly when it pairs all legs of the first part
among themselves and leaves on every component of the second part a free leg. -/
theorem vacColour_partsPairs (hD : D.graph.LegsOnVertices) (c : D.V ⊕ D.L → Fin 2)
    (hc : D.IsNodeColoring c) (m₀ : LegPairs (D.part c hc 0).L)
    (m₁ : LegPairs (D.part c hc 1).L) (h₀ : ∀ x, m₀.1 x ≠ x)
    (h₁ : AllLinked ((D.part c hc 1).graph.glue m₁.1 (glueValid_of_involutive _ m₁.2))) :
    vacColour D hD (partsPairs D c hc m₀ m₁) = c := by
  obtain ⟨g, hg⟩ := glue_partsPairs D c hc m₀ m₁
  have hv : ∀ v, vacVertex D (partsPairs D c hc m₀ m₁) v = c (Sum.inl v) := by
    intro v
    obtain ⟨v, rfl⟩ := (partVertexEquiv D c hc).surjective v
    unfold vacVertex
    rw [hg]
    rcases v with v | v
    · rw [show c (Sum.inl (partVertexEquiv D c hc (Sum.inl v))) = 0 from v.2, if_neg]
      rintro ⟨l, hl⟩
      have h := Linked.map_sumCongr (partVertexEquiv D c hc).symm g.symm hl
      have e := map_map_symm
        (((D.part c hc 0).graph.glue m₀.1 (glueValid_of_involutive _ m₀.2)).sum
          ((D.part c hc 1).graph.glue m₁.1 (glueValid_of_involutive _ m₁.2)))
        (halfEdgeEquiv (partVertexEquiv D c hc) g)
      erw [e] at h
      simp only [Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply] at h
      obtain ⟨b', hb', -⟩ := Linked.of_sum_inl (a := Sum.inl v) h
      rcases b' with w | x
      · simp at hb'
      · exact h₀ x.1 x.2
    · rw [show c (Sum.inl (partVertexEquiv D c hc (Sum.inr v))) = 1 from v.2, if_pos]
      obtain ⟨l, hl⟩ := h₁ v
      exact ⟨g (Sum.inr l), Linked.map_sumCongr (partVertexEquiv D c hc) g
        (Linked.sum_inr _ hl)⟩
  funext a
  rcases a with v | l
  · exact hv v
  · obtain ⟨⟨v, i⟩, h⟩ := hD l
    have h' := hc (Sum.inr l)
    rw [h] at h'
    exact ((vacColour_inr D hD _ h).trans (hv v)).trans h'

/-- A pairing with a given colouring comes from pairings of the two parts. -/
theorem exists_partsPairs (hD : D.graph.LegsOnVertices) (m : LegPairs D.L)
    (hc : D.IsNodeColoring (vacColour D hD m)) :
    ∃ m₀ m₁, partsPairs D (vacColour D hD m) hc m₀ m₁ = m ∧ (∀ x, m₀.1 x ≠ x) ∧
      AllLinked ((D.part (vacColour D hD m) hc 1).graph.glue m₁.1
        (glueValid_of_involutive _ m₁.2)) := by
  have hpres : ∀ l, vacColour D hD m (Sum.inr (m.1 l)) = vacColour D hD m (Sum.inr l) := by
    intro l
    by_cases hl : m.1 l = l
    · rw [hl]
    obtain ⟨⟨v, i⟩, hv⟩ := hD l
    obtain ⟨⟨w, j⟩, hw⟩ := hD (m.1 l)
    rw [vacColour_inr D hD m hv, vacColour_inr D hD m hw]
    refine vacVertex_congr D m ?_
    have hr : D.graph.Reach m.1 (Sum.inl (w, j)) (Sum.inl (v, i)) := by
      rw [← hv, ← hw]
      refine ((reach_pair D.graph m.1 (Sum.inr (m.1 l))).symm m.2).trans ?_
      have h := reach_legMap D.graph m.1 (Sum.inr (m.1 l))
      rw [legMap_inr, m.2] at h
      exact h.trans (reach_pair D.graph m.1 _)
    have hne : (Sum.inl (v, i) : HalfEdge D.V D.L) ≠ Sum.inl (w, j) := fun e =>
      hl (Sum.inr_injective (D.graph.pair_injective (hw.trans (e.symm.trans hv.symm))))
    have hp : (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).pair (Sum.inl (w, j)) =
        Sum.inl (v, i) := by
      apply glueIncl_injective m.1
      rw [glueIncl_glue_pair]
      exact D.graph.glueEnd_eq_of_reach m.2 rfl rfl hne hr
    have h := (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).linked_pair (Sum.inl (w, j))
    rwa [hp] at h
  let r : ∀ i : Fin 2, LegPairs (D.part (vacColour D hD m) hc i).L := fun i =>
    ⟨fun x => ⟨m.1 x.1, (hpres x.1).trans x.2⟩, fun x => Subtype.ext (m.2 x.1)⟩
  have heq : partsPairs D (vacColour D hD m) hc (r 0) (r 1) = m := by
    refine Subtype.ext (funext fun l => ?_)
    obtain ⟨x, rfl⟩ := (partLegEquiv D (vacColour D hD m) hc).surjective l
    rw [partsPairs_apply]
    rcases x with x | x <;> rfl
  obtain ⟨g, hg⟩ := glue_partsPairs D (vacColour D hD m) hc (r 0) (r 1)
  refine ⟨r 0, r 1, heq, fun x hx => ?_, fun v => ?_⟩
  · have h1 : vacColour D hD m (Sum.inr x.1) = 1 := by
      obtain ⟨⟨v, i⟩, hv⟩ := hD x.1
      rw [vacColour_inr D hD m hv, vacVertex, if_pos]
      have hxl : m.1 x.1 = x.1 := congrArg Subtype.val hx
      refine ⟨⟨x.1, hxl⟩, ?_⟩
      have hp : (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).pair
          (Sum.inr ⟨x.1, hxl⟩) = Sum.inl (v, i) := by
        apply glueIncl_injective m.1
        rw [glueIncl_glue_pair]
        refine D.graph.glueEnd_eq_of_reach m.2 (congrArg Sum.inr hxl) rfl Sum.inl_ne_inr ?_
        change D.graph.Reach m.1 (Sum.inr x.1) (Sum.inl (v, i))
        rw [← hv]
        exact reach_pair _ _ _
      have h := (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2)).linked_pair
        (Sum.inr ⟨x.1, hxl⟩)
      rw [hp] at h
      exact h.symm
    exact absurd (x.2.symm.trans h1) (by decide)
  · have hv : vacVertex D (partsPairs D (vacColour D hD m) hc (r 0) (r 1)) v.1 = 1 :=
      (congrArg (fun m' => vacVertex D m' v.1) heq).trans v.2
    unfold vacVertex at hv
    split_ifs at hv with hex
    swap
    · exact absurd hv (by decide)
    obtain ⟨l, hl⟩ := hex
    obtain ⟨l, rfl⟩ := g.surjective l
    rw [hg] at hl
    have h := Linked.map_sumCongr (partVertexEquiv D (vacColour D hD m) hc).symm g.symm hl
    have e := map_map_symm
      (((D.part (vacColour D hD m) hc 0).graph.glue (r 0).1 (glueValid_of_involutive _ (r 0).2)).sum
        ((D.part (vacColour D hD m) hc 1).graph.glue (r 1).1 (glueValid_of_involutive _ (r 1).2)))
      (halfEdgeEquiv (partVertexEquiv D (vacColour D hD m) hc) g)
    erw [e] at h
    have hve : (partVertexEquiv D (vacColour D hD m) hc).symm v.1 = Sum.inr v :=
      (Equiv.symm_apply_eq _).mpr rfl
    simp only [Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, hve] at h
    obtain ⟨b', hb', hlink⟩ := Linked.of_sum_inr (a := Sum.inl v) h
    rcases b' with w | x
    · simp at hb'
    · exact ⟨x, hlink⟩

end colouring

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} (Λ A : Matrix (Colour p) (Colour p) k)

/-- The value of the two parts: the first is paired in the first stage alone, the second in both
stages with a leg left on every component after the first. -/
def vacuumSplit :
    TangleSpace k (colourKinds (p + p)) →ₗ[k] TangleSpace k (colourKinds (p + p)) →ₗ[k]
      Space k Empty :=
  (LinearMap.mul k (Space k Empty)).compl₁₂ (strutPairing (firstMatrix Λ))
    ((strutPairing A).comp (firstStageMap Λ))

/-- The term of a pairing of the legs in the pairing of the two stages. -/
def stageTerm {L V : Type} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
    (G : Diagram V L) (col : L → Colour (p + p)) (m : LegPairs L) : Space k Empty :=
  pairWeight (firstWeight Λ col) m.1 •
    glueThroughStruts (secondMatrix Λ A) (fun l : {l : L // m.1 l = l} => col l.1)
      (Space.contract k 0 m.1 m.2 (G.cls k))

/-- The term of pairings of the two parts is the product. -/
theorem stageTerm_partsPairs (D : TangleDiagram (Colour (p + p))) (hD : D.graph.LegsOnVertices)
    (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) (m₀ : LegPairs (D.part c hc 0).L)
    (m₁ : LegPairs (D.part c hc 1).L) (h₀ : ∀ x, m₀.1 x ≠ x) :
    stageTerm Λ A D.graph D.site (partsPairs D c hc m₀ m₁) =
      (pairWeight (firstWeight Λ (D.part c hc 0).site) m₀.1 •
          closeUp m₀ ((D.part c hc 0).graph.cls k)) *
        stageTerm Λ A (D.part c hc 1).graph (D.part c hc 1).site m₁ := by
  have hgg := partsPairs_apply D c hc m₀ m₁
  have hcls : D.graph.cls k = Space.relabelLegs k (partLegEquiv D c hc)
      (((D.part c hc 0).graph.sum (D.part c hc 1).graph).cls k) := by
    conv_rhs => rw [Space.relabelLegs_cls, ← Diagram.cls_relabel _ (partVertexEquiv D c hc)]
    refine congrArg (fun G : Diagram D.V D.L => G.cls k) ((graph_eq_sum_parts D c hc).trans ?_)
    rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
    refine congrArg (fun e => Diagram.map e _) ?_
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  have hw : ∀ z, firstWeight Λ D.site (Sym2.map (partLegEquiv D c hc) z) =
      symEntry (-firstMatrix Λ)
        (fun x => D.site (partLegEquiv D c hc x)) z := fun z => symEntry_map _ _ _ z
  have hs₀ : (fun x => D.site (partLegEquiv D c hc (Sum.inl x))) = (D.part c hc 0).site :=
    funext fun x => (site_part D c hc 0 x).symm
  have hs₁ : (fun x => D.site (partLegEquiv D c hc (Sum.inr x))) = (D.part c hc 1).site :=
    funext fun x => (site_part D c hc 1 x).symm
  have : IsEmpty {x // m₀.1 x = x} := ⟨fun x => h₀ x.1 x.2⟩
  rw [stageTerm, stageTerm, pairWeight_congr (partLegEquiv D c hc) _ _ hw (sumPairs m₀ m₁) _ hgg,
    pairWeight_sumPairs, hcls,
    Space.contract_relabelLegs k 0 (partLegEquiv D c hc) (sumPairs m₀ m₁).2
      (partsPairs D c hc m₀ m₁).2 hgg,
    Space.contract_cls_of_legsOnVertices ((legsOnVertices_part D hD c hc 0).sum
      (legsOnVertices_part D hD c hc 1)) (sumPairs m₀ m₁).2, glue_sumPairs]
  have hmap : (((((D.part c hc 0).graph.glue m₀.1 (glueValid_of_involutive _ m₀.2)).sum
      ((D.part c hc 1).graph.glue m₁.1 (glueValid_of_involutive _ m₁.2))).map
        (halfEdgeEquiv (Equiv.refl _) (sumPairsFixed m₀ m₁))).cls k) =
      Space.relabelLegs k (sumPairsFixed m₀ m₁)
        ((((D.part c hc 0).graph.glue m₀.1 (glueValid_of_involutive _ m₀.2)).sum
          ((D.part c hc 1).graph.glue m₁.1 (glueValid_of_involutive _ m₁.2))).cls k) := by
    rw [Space.relabelLegs_cls]
    refine congrArg (fun G : Diagram _ _ => G.cls k) ?_
    rw [Diagram.relabelLegs]
    refine congrArg (fun e => Diagram.map e _) ?_
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  rw [hmap, Space.relabelLegs_relabelLegs,
    glueThroughStruts_relabelLegs (secondMatrix Λ A) _
      (Sum.elim (fun x : {x // m₀.1 x = x} => (D.part c hc 0).site x.1)
        (fun y : {y // m₁.1 y = y} => (D.part c hc 1).site y.1)) _ ?_,
    glueThroughStruts_sum_of_isEmpty ((legsOnVertices_part D hD c hc 1).glue m₁.2 _),
    closeUp_of_ne, Space.contract_cls_of_legsOnVertices (legsOnVertices_part D hD c hc 0) m₀.2,
    Space.contract_cls_of_legsOnVertices (legsOnVertices_part D hD c hc 1) m₁.2]
  · simp only [symEntry_map, hs₀, hs₁]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  · rintro (x | y)
    · exact congrFun hs₀ x.1
    · exact congrFun hs₁ y.1

/-- **The components without legs split off**: the pairing of the two stages without condition
is the split sum of the values of the two parts. -/
theorem strutPairing_eq_splitSum (D : TangleDiagram (Colour (p + p)))
    (hD : D.graph.LegsOnVertices) :
    strutPairing (firstMatrix Λ + secondMatrix Λ A) (of k _ D) = splitSum (vacuumSplit Λ A) D := by
  classical
  rw [strutPairing, TangleSpace.lift_of, glueThroughStruts_two_stage Λ A hD]
  refine Eq.trans ((Finset.sum_fiberwise Finset.univ (vacColour D hD) fun m : LegPairs D.L =>
    stageTerm Λ A D.graph D.site m).symm) ?_
  rw [splitSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  swap
  · rw [dif_neg hc]
    exact Finset.sum_eq_zero fun m hm =>
      absurd ((Finset.mem_filter.mp hm).2 ▸ isNodeColoring_vacColour D hD m) hc
  rw [dif_pos hc, vacuumSplit, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', firstStageMap_of,
    strutPairing_firstStage Λ A (legsOnVertices_part D hD c hc 1)]
  rw [strutPairing, TangleSpace.lift_of, glueThroughStruts_eq_sum, Finset.sum_mul_sum,
    ← Finset.sum_product']
  symm
  refine Eq.trans (Finset.sum_subset (Finset.filter_subset (fun x :
      LegPairs (D.part c hc 0).L × LegPairs (D.part c hc 1).L => (∀ y, x.1.1 y ≠ y) ∧
        AllLinked ((D.part c hc 1).graph.glue x.2.1 (glueValid_of_involutive _ x.2.2))) _)
    fun x _ hx => ?_).symm ?_
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, not_and] at hx
    by_cases h₀ : ∀ y, x.1.1 y ≠ y
    · rw [if_neg (hx h₀), smul_zero, mul_zero]
    · obtain ⟨y, hy⟩ := not_forall_not.mp h₀
      simp [closeUp_of_fixed x.1 hy]
  refine Finset.sum_bij (fun x _ => partsPairs D c hc x.1 x.2) (fun x hx => ?_)
    (fun x _ y _ hxy => ?_) (fun m hm => ?_) fun x hx => ?_
  · obtain ⟨h₀, h₁⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, vacColour_partsPairs D hD c hc x.1 x.2 h₀ h₁⟩
  · have h := fun z => congrArg (partLegEquiv D c hc).symm
      (congrFun (congrArg Subtype.val hxy) (partLegEquiv D c hc z))
    simp only [partsPairs_apply, Equiv.symm_apply_apply] at h
    exact Prod.ext (Subtype.ext (funext fun z => Sum.inl_injective (h (Sum.inl z))))
      (Subtype.ext (funext fun z => Sum.inr_injective (h (Sum.inr z))))
  · obtain rfl := (Finset.mem_filter.mp hm).2
    obtain ⟨m₀, m₁, he, h₀, h₁⟩ := exists_partsPairs D hD m hc
    exact ⟨(m₀, m₁), Finset.mem_filter.mpr
      ⟨Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _), h₀, h₁⟩, he⟩
  · obtain ⟨h₀, h₁⟩ := (Finset.mem_filter.mp hx).2
    rw [stageTerm_partsPairs Λ A D hD c hc x.1 x.2 h₀, if_pos h₁, stageTerm]

end GaussianParts

end Jacobi

end
