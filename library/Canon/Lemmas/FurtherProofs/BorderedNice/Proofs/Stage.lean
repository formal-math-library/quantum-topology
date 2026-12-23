/-
The curve systems of the capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.CapCircles

/-!
# Stages on the capped surface

A stage of the algorithm for bordered diagrams is a family of free circles on the side of the
diagram in the capped surface.  They cross the lower circles, leave that side connected and are
reached from given circles by fingers across the lower ones.  With the collar and the circles on the
side of the cap they make the upper family of a transverse system of curves.

## Main definitions

* `FurtherProofs.BorderedNice.IsFinger`: a finger of a family across a lower circle.
* `FurtherProofs.BorderedNice.IsFreeSystem`: the families of free circles.
* `FurtherProofs.BorderedNice.stageSystem`: their systems of curves.

## Main results

* `FurtherProofs.BorderedNice.IsFreeSystem.exists_frame`: the systems have frames.
* `FurtherProofs.BorderedNice.IsFreeSystem.capSide_inter_complement`: the side of the cap
  off the curves.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice FloerAnalysis.Cells

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- The capped surface is compact. -/
instance : CompactSpace (GluedSurface C H) := (isOfType_gluedSurface C H).compactSpace

/-- The capped surface is connected. -/
instance : ConnectedSpace (GluedSurface C H) := (isOfType_gluedSurface C H).connectedSpace

/-- The frame of the capped surface: all of it, with nothing completed. -/
def cappedFrame : Sutured.Nice.Frame (GluedSurface C H) where
  Closed := GluedSurface C H
  surface := univ
  isOpen_surface := isOpen_univ
  embedding := id
  num := 0
  added _ i := i.elim0
  contMDiff_added _ i := i.elim0
  pad i := i.elim0
  pad_mem _ i := i.elim0
  pad_notMem i := i.elim0
  crossing_notMem i := i.elim0
  region := ∅
  isClosed_region := isClosed_empty
  subset_closure_interior := empty_subset _
  frontier_region := by simp
  disjoint_interior _ i := i.elim0

/-- The charts of the capped surface in the plane. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (GluedSurface C H) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (cappedFrame C H).Closed)

/-- The capped surface is smooth in these charts. -/
instance : IsManifold (𝓡 2) ∞ (GluedSurface C H) :=
  inferInstanceAs (IsManifold (𝓡 2) ∞ (cappedFrame C H).Closed)

/-- The capped surface. -/
abbrev Capped : Type := GluedSurface C H

/-- The number of curves of each family. -/
abbrev curveCount : ℕ := C.genus + H.genus

/-- The lower family: the α-circles and the glued arcs. -/
def lowerFamily (i : Fin (curveCount C H)) : Circle → Capped C H :=
  lowerCircle C H (lowerIndex C H i)

variable {C H} (γ : Fin C.genus → Circle → Capped C H) (b : Fin H.genus → Circle → Capped C H)

/-- The upper family: the circles of the cap and the free circles. -/
def upperFamily (i : Fin (curveCount C H)) : Circle → Capped C H :=
  Sum.elim γ b (upperIndex C H i)

/-- The system of both families with base points. -/
def stageSystem {n : ℕ} (w : Fin n → Capped C H) : CurveSystem (Capped C H) (curveCount C H) n :=
  ⟨fun i => range (lowerFamily C H i), fun i => range (upperFamily γ b i), w⟩

/-- A finger: in a chart of the side of the diagram onto the plane, where the lower circles are the
line `y = 1` and the free circles the line `y = 0`, an isotopy with compact support pushes these
onto the graph of the finger, which crosses the lower line twice. -/
def IsFinger (b b' : Fin H.genus → Circle → Capped C H) : Prop :=
  ∃ (c : OpenPartialHomeomorph (Capped C H) (EuclideanSpace ℝ (Fin 2)))
    (Φ : ℝ → Capped C H ≃ₘ⟮𝓡 2, 𝓡 2⟯ Capped C H) (K : Set (Capped C H)),
    IsPositiveChart (cappedFrame C H).orientation c ∧ c.target = univ ∧ c.source ⊆ outer C H ∧
    (∀ z ∈ c.source, (z ∈ circleSet (lowerCircle C H) ↔ c z 1 = 1) ∧
      (z ∈ ⋃ j, range (b j) ↔ c z 1 = 0) ∧
      (z ∈ ⋃ j, range (b' j) ↔ c z 1 = fingerProfile (c z 0))) ∧
    IsCompact K ∧ K ⊆ c.source ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Capped C H => Φ p.1 p.2) ∧
    (∀ z, Φ 0 z = z) ∧ (∀ t z, z ∉ K → Φ t z = z) ∧ ∀ j, b' j = Φ 1 ∘ b j

/-- Free circles of a stage: smooth, disjoint, on the side of the diagram, crossing the lower
circles, with connected complement there and reached from the circles `b₀` by fingers. -/
structure IsFreeSystem (b₀ b : Fin H.genus → Circle → Capped C H) : Prop where
  /-- The circles of the cap complete them. -/
  isCapSystem : IsCapSystem C H γ
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)
  /-- They are disjoint. -/
  disjoint : Pairwise fun j j' => Disjoint (range (b j)) (range (b j'))
  /-- They are on the side of the diagram. -/
  mem_outer : ∀ j t, b j t ∈ outer C H
  /-- They cross the lower circles. -/
  crosses : ∀ i j s t, lowerCircle C H i s = b j t →
    ((starRingEnd ℂ) (velocity (lowerCircle C H i) s) * velocity (b j) t).im ≠ 0
  /-- Their complement on that side is connected. -/
  isPreconnected : IsPreconnected (outer C H \ ⋃ j, range (b j))
  /-- Fingers lead to them. -/
  reached : Relation.ReflTransGen IsFinger b₀ b

variable {γ b} {b₀ : Fin H.genus → Circle → Capped C H}

/-- The lower circles are smoothly embedded. -/
theorem lowerFamily_isSmoothEmbedding (i : Fin (curveCount C H)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerFamily C H i) :=
  (lowerCircle_spec C H).1 _

namespace IsFreeSystem

variable (hb : IsFreeSystem γ b₀ b)
include hb

/-- The upper circles are smoothly embedded. -/
theorem upperFamily_isSmoothEmbedding (i : Fin (curveCount C H)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperFamily γ b i) := by
  unfold upperFamily
  rcases upperIndex C H i with j | j
  exacts [hb.isCapSystem.isSmoothEmbedding j, hb.isSmoothEmbedding j]

/-- The free circles miss those of the cap. -/
theorem disjoint_cap (l : Fin C.genus) (j : Fin H.genus) :
    Disjoint (range (γ l)) (range (b j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨t, ht⟩
  exact hb.isCapSystem.notMem_outer l u (ht ▸ hb.mem_outer j t)

/-- The upper circles are disjoint. -/
theorem upperFamily_disjoint :
    Pairwise fun i i' => Disjoint (range (upperFamily γ b i)) (range (upperFamily γ b i')) := by
  intro i i' hii
  have hne := (upperIndex C H).injective.ne hii
  simp only [upperFamily]
  revert hne
  generalize upperIndex C H i = x
  generalize upperIndex C H i' = y
  intro hne
  rcases x with x | x <;> rcases y with y | y
  · exact hb.isCapSystem.disjoint fun e => hne (congrArg Sum.inl e)
  · exact hb.disjoint_cap x y
  · exact (hb.disjoint_cap y x).symm
  · exact hb.disjoint fun e => hne (congrArg Sum.inr e)

/-- The pair of families. -/
theorem exists_curvePair : ∃ P : CurvePair (Capped C H) (curveCount C H),
    (∀ i, P.curve false i = lowerFamily C H i) ∧ (∀ i, P.curve true i = upperFamily γ b i) ∧
      ∀ a i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path a i) := by
  have hfam : ∀ f : Fin (curveCount C H) → Circle → Capped C H,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f i)) →
      (Pairwise fun i i' => Disjoint (range (f i)) (range (f i'))) → IsCurveFamily f :=
    fun f hs hd => ⟨fun i => (hs i).isEmbedding.injective, hd,
      fun i => ((hs i).comp_circleExp (by simp)).1.of_le (by simp),
      fun i s => BorderedFloer.DomainFiniteness.velocity_ne_zero (hs i) s⟩
  refine ⟨⟨fun a => bif a then upperFamily γ b else lowerFamily C H, ?_, ?_⟩, fun _ => rfl,
    fun _ => rfl, fun a i => ?_⟩
  · rintro (_ | _)
    · exact hfam _ lowerFamily_isSmoothEmbedding
        fun _ _ h => (lowerCircle_spec C H).2 ((lowerIndex C H).injective.ne h)
    · exact hfam _ hb.upperFamily_isSmoothEmbedding hb.upperFamily_disjoint
  · intro i i' s t
    simp only [cond_false, cond_true, lowerFamily, upperFamily]
    rcases upperIndex C H i' with j | j
    exacts [hb.isCapSystem.crosses _ j s t, hb.crosses _ j s t]
  · cases a
    exacts [((lowerFamily_isSmoothEmbedding i).comp_circleExp (by simp)).1,
      ((hb.upperFamily_isSmoothEmbedding i).comp_circleExp (by simp)).1]

/-- **The systems of a stage have frames.** -/
theorem exists_frame {n : ℕ} (w : Fin n → Capped C H) :
    Nonempty ((stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) := by
  obtain ⟨P, hl, hu, hsm⟩ := hb.exists_curvePair
  obtain ⟨G, -⟩ := Sutured.Nice.exists_pairFrame (F := cappedFrame C H) P w hsm
  have e : Sutured.Nice.pairSystem (F := cappedFrame C H) P w = stageSystem γ b w := by
    simp only [Sutured.Nice.pairSystem, stageSystem, hl, hu]
    rfl
  exact ⟨e ▸ G⟩

omit hb

end IsFreeSystem

variable {n : ℕ} (w : Fin n → Capped C H)

/-- The lower family is the lower circles of the glued diagram. -/
theorem alphaUnion_stageSystem :
    (stageSystem γ b w).alphaUnion = circleSet (lowerCircle C H) :=
  (lowerIndex C H).surjective.iUnion_comp fun i => range (lowerCircle C H i)

/-- The upper family is the circles of the cap and the free circles. -/
theorem betaUnion_stageSystem :
    (stageSystem γ b w).betaUnion = (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) := by
  have : (stageSystem γ b w).betaUnion = ⋃ x, range (Sum.elim γ b x : Circle → Capped C H) :=
    (upperIndex C H).surjective.iUnion_comp fun x =>
      range (Sum.elim γ b x : Circle → Capped C H)
  rw [this, iUnion_sum]
  rfl

/-- A free circle is a curve of the upper family. -/
theorem exists_beta_eq (j : Fin H.genus) :
    ∃ i, upperIndex C H i = .inr j ∧ (stageSystem γ b w).beta i = range (b j) := by
  refine ⟨(upperIndex C H).symm (.inr j), Equiv.apply_symm_apply _ _, ?_⟩
  show range (upperFamily γ b _) = _
  rw [upperFamily, Equiv.apply_symm_apply]
  rfl

namespace IsFreeSystem

variable (hb : IsFreeSystem γ b₀ b)
include hb

/-- Every free circle misses the side of the cap. -/
theorem disjoint_capSide (j : Fin H.genus) : Disjoint (capSide C H) (range (b j)) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨t, rfl⟩
  exact hp (.inl (hb.mem_outer j t))

/-- Off the curves the side of the cap is the side off the lower circles and those of the cap. -/
theorem capSide_inter_complement :
    capSide C H ∩ (stageSystem γ b w).complement =
      capSide C H \ (circleSet (lowerCircle C H) ∪ ⋃ l, range (γ l)) := by
  ext p
  change p ∈ capSide C H ∧ p ∉ (stageSystem γ b w).alphaUnion ∪ (stageSystem γ b w).betaUnion ↔ _
  rw [alphaUnion_stageSystem, betaUnion_stageSystem]
  refine ⟨fun h => ⟨h.1, fun hl => h.2 (hl.imp_right .inl)⟩, fun h => ⟨h.1, ?_⟩⟩
  rintro (hl | hu | hu)
  · exact h.2 (.inl hl)
  · exact h.2 (.inr hu)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    exact Set.disjoint_left.1 (hb.disjoint_capSide j) h.1 hj

end IsFreeSystem

end FurtherProofs.BorderedNice
