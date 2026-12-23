/-
The curve systems of the capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.PairSystem
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap

/-!
# Stages on the capped surface

A stage of the algorithm for bordered diagrams is a family of free circles on the side of the
diagram in the capped surface.  They cross the lower circles, cut that side into one part and
are null homotopic in the handlebody.  With the collar they make the upper family of a transverse
system of curves.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem`: the families of free circles.
* `FloerTheory.BorderedUniqueness.Nice.stageSystem`: their systems of curves.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.exists_frame`: the systems have frames.
* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.capSide_inter_complement`: the side of the cap
  off the curves.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest Canon.Floer.Heegaard FloerAnalysis.Cells

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable (H : AnalyticBorderedDiagram torusCircle)

instance : CompactSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).compactSpace

instance : ConnectedSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).connectedSpace

/-- The frame of the capped surface: all of it, with nothing completed. -/
def cappedFrame : Sutured.Nice.Frame (GluedSurface cap H) where
  Closed := GluedSurface cap H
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
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (GluedSurface cap H) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (cappedFrame H).Closed)

/-- The capped surface is smooth in these charts. -/
instance : IsManifold (𝓡 2) ∞ (GluedSurface cap H) :=
  inferInstanceAs (IsManifold (𝓡 2) ∞ (cappedFrame H).Closed)

/-- The capped surface. -/
abbrev Capped : Type := GluedSurface cap H

/-- The number of curves of each family. -/
abbrev curveCount : ℕ := cap.genus + H.genus

/-- The lower family: the α-circles and the glued arcs. -/
def lowerFamily (i : Fin (curveCount H)) : Circle → Capped H :=
  lowerCircle cap H (lowerIndex cap H i)

variable {H} (b : Fin H.genus → Circle → Capped H)

/-- The upper family: the collar and the free circles. -/
def upperFamily (i : Fin (curveCount H)) : Circle → Capped H :=
  Sum.elim (fun _ => collar H) b (upperIndex cap H i)

/-- The system of both families with base points. -/
def stageSystem {k : ℕ} (w : Fin k → Capped H) : CurveSystem (Capped H) (curveCount H) k :=
  ⟨fun i => range (lowerFamily H i), fun i => range (upperFamily b i), w⟩

/-- Free circles of a stage: smooth, disjoint, on the side of the diagram, crossing the lower
circles, with connected complement there and null homotopic after `Θ`. -/
structure IsFreeSystem {T : Type*} [TopologicalSpace T] (Θ : C(outer H, T)) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)
  /-- They are disjoint. -/
  disjoint : Pairwise fun j j' => Disjoint (range (b j)) (range (b j'))
  /-- They are on the side of the diagram. -/
  mem_outer : ∀ j t, b j t ∈ outer H
  /-- They cross the lower circles. -/
  crosses : ∀ i j s t, lowerCircle cap H i s = b j t →
    ((starRingEnd ℂ) (velocity (lowerCircle cap H i) s) * velocity (b j) t).im ≠ 0
  /-- Their complement on that side is connected. -/
  isPreconnected : IsPreconnected (outer H \ ⋃ j, range (b j))
  /-- They are null homotopic after `Θ`. -/
  nullhomotopic : ∀ j, (Θ.comp ⟨fun t => ⟨b j t, mem_outer j t⟩,
    (isSmoothEmbedding j).isEmbedding.continuous.subtype_mk _⟩).Nullhomotopic

variable {b} {T : Type*} [TopologicalSpace T] {Θ : C(outer H, T)}

theorem lowerFamily_isSmoothEmbedding (i : Fin (curveCount H)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerFamily H i) :=
  (lowerCircle_spec cap H).1 _

namespace IsFreeSystem

variable (hb : IsFreeSystem b Θ)
include hb

/-- The upper circles are smoothly embedded. -/
theorem upperFamily_isSmoothEmbedding (i : Fin (curveCount H)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperFamily b i) := by
  unfold upperFamily
  rcases upperIndex cap H i with j | j
  exacts [isSmoothEmbedding_collar H, hb.isSmoothEmbedding j]

/-- The free circles miss the collar. -/
theorem disjoint_collar (j : Fin H.genus) : Disjoint (range (collar H)) (range (b j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨t, ht⟩
  exact collar_notMem_outer H u (ht ▸ hb.mem_outer j t)

/-- The upper circles are disjoint. -/
theorem upperFamily_disjoint :
    Pairwise fun i i' => Disjoint (range (upperFamily b i)) (range (upperFamily b i')) := by
  intro i i' hii
  have hne := (upperIndex cap H).injective.ne hii
  simp only [upperFamily]
  revert hne
  generalize upperIndex cap H i = x
  generalize upperIndex cap H i' = y
  intro hne
  rcases x with x | x <;> rcases y with y | y
  · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) x y)) hne
  · exact hb.disjoint_collar y
  · exact (hb.disjoint_collar x).symm
  · exact hb.disjoint fun e => hne (congrArg Sum.inr e)

/-- The pair of families. -/
theorem exists_curvePair : ∃ P : CurvePair (Capped H) (curveCount H),
    (∀ i, P.curve false i = lowerFamily H i) ∧ (∀ i, P.curve true i = upperFamily b i) ∧
      ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path c i) := by
  have hfam : ∀ c : Fin (curveCount H) → Circle → Capped H,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
      (Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) → IsCurveFamily c :=
    fun c hs hd => ⟨fun i => (hs i).isEmbedding.injective, hd,
      fun i => ((hs i).comp_circleExp (by simp)).1.of_le (by simp),
      fun i s => BorderedFloer.DomainFiniteness.velocity_ne_zero (hs i) s⟩
  refine ⟨⟨fun c => bif c then upperFamily b else lowerFamily H, ?_, ?_⟩, fun _ => rfl,
    fun _ => rfl, fun c i => ?_⟩
  · rintro (_ | _)
    · exact hfam _ lowerFamily_isSmoothEmbedding
        fun _ _ h => (lowerCircle_spec cap H).2 ((lowerIndex cap H).injective.ne h)
    · exact hfam _ hb.upperFamily_isSmoothEmbedding hb.upperFamily_disjoint
  · intro i i' s t
    simp only [cond_false, cond_true, lowerFamily, upperFamily]
    rcases upperIndex cap H i' with j | j
    exacts [crosses_collar H _ s t, hb.crosses _ j s t]
  · cases c
    exacts [((lowerFamily_isSmoothEmbedding i).comp_circleExp (by simp)).1,
      ((hb.upperFamily_isSmoothEmbedding i).comp_circleExp (by simp)).1]

/-- **The systems of a stage have frames.** -/
theorem exists_frame {k : ℕ} (w : Fin k → Capped H) :
    Nonempty ((stageSystem b w).CurveFrame (cappedFrame H).orientation) := by
  obtain ⟨P, hl, hu, hsm⟩ := hb.exists_curvePair
  obtain ⟨G, -⟩ := Sutured.Nice.exists_pairFrame (F := cappedFrame H) P w hsm
  have e : Sutured.Nice.pairSystem (F := cappedFrame H) P w = stageSystem b w := by
    simp only [Sutured.Nice.pairSystem, stageSystem, hl, hu]
    rfl
  exact ⟨e ▸ G⟩

omit hb

end IsFreeSystem

variable {k : ℕ} (w : Fin k → Capped H)

/-- The lower family is the lower circles of the glued diagram. -/
theorem alphaUnion_stageSystem :
    (stageSystem b w).alphaUnion = circleSet (lowerCircle cap H) :=
  (lowerIndex cap H).surjective.iUnion_comp fun i => range (lowerCircle cap H i)

/-- The upper family is the collar and the free circles. -/
theorem betaUnion_stageSystem :
    (stageSystem b w).betaUnion = range (collar H) ∪ ⋃ j, range (b j) := by
  have : (stageSystem b w).betaUnion =
      ⋃ x, range (Sum.elim (fun _ => collar H) b x : Circle → Capped H) :=
    (upperIndex cap H).surjective.iUnion_comp fun x =>
      range (Sum.elim (fun _ => collar H) b x : Circle → Capped H)
  rw [this]
  ext p
  constructor
  · intro hp
    obtain ⟨x | x, hx⟩ := mem_iUnion.1 hp
    exacts [.inl hx, .inr (mem_iUnion.2 ⟨x, hx⟩)]
  · rintro (hp | hp)
    · exact mem_iUnion.2 ⟨.inl ⟨0, Nat.zero_lt_one⟩, hp⟩
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨.inr x, hx⟩

/-- A free circle is a curve of the upper family. -/
theorem exists_beta_eq (j : Fin H.genus) :
    ∃ i, upperIndex cap H i = .inr j ∧ (stageSystem b w).beta i = range (b j) := by
  refine ⟨(upperIndex cap H).symm (.inr j), Equiv.apply_symm_apply _ _, ?_⟩
  show range (upperFamily b _) = _
  rw [upperFamily, Equiv.apply_symm_apply]
  rfl

namespace IsFreeSystem

variable (hb : IsFreeSystem b Θ)
include hb

/-- Every free circle misses the side of the cap. -/
theorem disjoint_capSide (j : Fin H.genus) : Disjoint (capSide H) (range (b j)) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨t, rfl⟩
  exact hp (.inl (hb.mem_outer j t))

/-- Off the curves the side of the cap is the side off the lower circles alone. -/
theorem capSide_inter_complement :
    capSide H ∩ (stageSystem b w).complement = capSide H \ circleSet (lowerCircle cap H) := by
  ext p
  change p ∈ capSide H ∧ p ∉ (stageSystem b w).alphaUnion ∪ (stageSystem b w).betaUnion ↔ _
  rw [alphaUnion_stageSystem, betaUnion_stageSystem]
  refine ⟨fun h => ⟨h.1, fun hl => h.2 (.inl hl)⟩, fun h => ⟨h.1, ?_⟩⟩
  rintro (hl | hu | hu)
  · exact h.2 hl
  · exact h.1 (.inr hu)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    exact Set.disjoint_left.1 (hb.disjoint_capSide j) h.1 hj

/-- The base point of the cap is off the curves. -/
theorem gluedBasepoint_mem_complement :
    (gluedBasepoint cap H : Capped H) ∈ (stageSystem b w).complement :=
  ((hb.capSide_inter_complement w).symm.subset (gluedBasepoint_mem H)).2

end IsFreeSystem

end FloerTheory.BorderedUniqueness.Nice
