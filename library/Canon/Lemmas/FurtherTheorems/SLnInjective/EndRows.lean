/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.SLn.Stated

/-!
# A web with all states at its ends

The ends of a web on the walls are listed, with their directions.  The classes of the web with all
states at these ends form a row, and the relations at a wall are relations between rows.  A row
depends on the walls of the ends and on the order of their heights on each wall.

## Main definitions

* `FurtherTheorems.SLnInjective.HasEnds W p d`: the points `p i` are the ends of the web `W`.
* `FurtherTheorems.SLnInjective.HasEnds.restate`: the web with given states at its ends.
* `FurtherTheorems.SLnInjective.IsOrdered p w r`: the walls of the ends and their order.
* `FurtherTheorems.SLnInjective.IsRow o v d w r G`: the classes of a web with all states.

## Main results

* `FurtherTheorems.SLnInjective.exists_isRow`: every web belongs to a row.
* `FurtherTheorems.SLnInjective.IsRow.reindex`, `IsRow.congr`: changes of the list.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {ι κ : Type*}

/-- The points `p i` are the ends on the walls of the web `W`, tails where `d i` is `true` and heads
where it is `false`. -/
def HasEnds (W : FramedWeb (𝓡∂ 2) S n) (p : ι → S × ℝ) (d : ι → Bool) : Prop :=
  ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
    (x : ι → Fin nE × Bool), IsWebParam n c e ∧ W.frames = webFrames c e ∧
      W.vertices = webVertices e ∧ W.states = webStates e s ∧ Function.Injective x ∧
      range x = {y | (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S} ∧
      ∀ i, (endFrame e (x i)).proj = p i ∧ d i = !(x i).2

variable {W : FramedWeb (𝓡∂ 2) S n} {p : ι → S × ℝ} {d : ι → Bool}

/-- The web `W` with the state `s i` at the end `p i`. -/
def HasEnds.restate (h : HasEnds W p d) (s : ι → Fin n) : FramedWeb (𝓡∂ 2) S n where
  frames := W.frames
  vertices := W.vertices
  states k := {q | ∃ i, s i = k ∧ p i = q}
  exists_param := by
    classical
    obtain ⟨nC, nE, c, e, s₀, x, hp, hf, hv, -, hx, hr, he⟩ := h
    refine ⟨nC, nE, c, e, fun j b => if h : ∃ i, x i = (j, b) then s h.choose else s₀ j b, hp, hf,
      hv, funext fun k => Set.ext fun q => ?_⟩
    have hs : ∀ i, (if h : ∃ i', x i' = ((x i).1, (x i).2) then s h.choose else
        s₀ (x i).1 (x i).2) = s i := fun i => by
      have h : ∃ i', x i' = ((x i).1, (x i).2) := ⟨i, rfl⟩
      rw [dif_pos h, hx h.choose_spec]
    constructor
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨(he i).1 ▸ hr.subset (mem_range_self i), x i, (he i).1, hs i⟩
    · rintro ⟨hq, y, rfl, hk⟩
      obtain ⟨i, rfl⟩ := hr.superset hq
      exact ⟨i, (hs i).symm.trans hk, (he i).1.symm⟩

/-- The end `p i` is on the wall `w i`, and on each wall the heights of the ends are in the order of
the numbers `r i`. -/
def IsOrdered (p : ι → S × ℝ) (w : ι → Set S) (r : ι → ℝ) : Prop :=
  (∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 = w i) ∧
    ∀ i j, w i = w j → ((p i).2 < (p j).2 ↔ r i < r j)

variable (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] (v : Rˣ)

/-- The values of `G` are the classes of one web with all states at its ends: the end `i` is a tail
if `d i` is `true` and a head otherwise, it is on the wall `w i`, and the heights on each wall are
in the order of the numbers `r i`. -/
def IsRow (d : ι → Bool) (w : ι → Set S) (r : ι → ℝ) (G : (ι → Fin n) → StatedSLnSkein n o R v) :
    Prop :=
  ∃ (W : FramedWeb (𝓡∂ 2) S n) (p : ι → S × ℝ) (h : HasEnds W p d), IsOrdered p w r ∧
    ∀ s, G s = StatedSLnSkein.mk o R v (h.restate s)

variable {o v} {w : ι → Set S} {r : ι → ℝ} {G : (ι → Fin n) → StatedSLnSkein n o R v}

/-- The numbers may be replaced by others in the same order on each wall. -/
theorem IsRow.congr (h : IsRow o v d w r G) {r' : ι → ℝ}
    (hr : ∀ i j, w i = w j → (r i < r j ↔ r' i < r' j)) : IsRow o v d w r' G := by
  obtain ⟨W, p, hW, h1, h2⟩ := h
  exact ⟨W, p, hW, ⟨h1.1, fun i j hij => (h1.2 i j hij).trans (hr i j hij)⟩, h2⟩

theorem HasEnds.comp (h : HasEnds W p d) (σ : κ ≃ ι) : HasEnds W (p ∘ σ) (d ∘ σ) := by
  obtain ⟨nC, nE, c, e, s₀, x, hp, hf, hv, hs, hx, hr, he⟩ := h
  exact ⟨nC, nE, c, e, s₀, x ∘ σ, hp, hf, hv, hs, hx.comp σ.injective,
    (σ.surjective.range_comp x).trans hr, fun i => he (σ i)⟩

/-- The web with given states at its ends, listed by another type. -/
theorem HasEnds.restate_comp (h : HasEnds W p d) (σ : κ ≃ ι) (s : ι → Fin n) :
    (h.comp σ).restate (s ∘ σ) = h.restate s := by
  refine FramedWeb.ext rfl rfl (funext fun k => Set.ext fun q => ?_)
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨σ i, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨σ.symm i, congrArg s (σ.apply_symm_apply i), congrArg p (σ.apply_symm_apply i)⟩

/-- The ends may be listed by another type. -/
theorem IsRow.reindex (h : IsRow o v d w r G) (σ : κ ≃ ι) :
    IsRow o v (d ∘ σ) (w ∘ σ) (r ∘ σ) fun s => G (s ∘ σ.symm) := by
  obtain ⟨W, p, hW, h1, h2⟩ := h
  refine ⟨W, p ∘ σ, hW.comp σ, ⟨fun i => h1.1 (σ i), fun i j => h1.2 (σ i) (σ j)⟩,
    fun s => (h2 _).trans (congrArg (StatedSLnSkein.mk o R v) ?_)⟩
  rw [← hW.restate_comp σ, Function.comp_assoc, σ.symm_comp_self, Function.comp_id]

/-- Every web has finitely many ends. -/
theorem exists_hasEnds (W : FramedWeb (𝓡∂ 2) S n) :
    ∃ (m : ℕ) (p : Fin m → S × ℝ) (d : Fin m → Bool), HasEnds W p d := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin {y : Fin nE × Bool |
    (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S}
  exact ⟨m, fun i => (endFrame e (f.symm i)).proj, fun i => !(f.symm i).1.2, nC, nE, c, e, s,
    fun i => f.symm i, hp, hf, hv, hs, Subtype.val_injective.comp f.symm.injective,
    (f.symm.surjective.range_comp _).trans Subtype.range_coe, fun i => ⟨rfl, rfl⟩⟩

/-- The states of a web are states at its ends. -/
theorem HasEnds.exists_restate_eq (h : HasEnds W p d) : ∃ s, h.restate s = W := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, he⟩ := id h
  refine ⟨fun i => s (x i).1 (x i).2, FramedWeb.ext rfl rfl (hs ▸ funext fun k =>
    Set.ext fun q => ?_)⟩
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨(he i).1 ▸ hr.subset (mem_range_self i), x i, (he i).1, rfl⟩
  · rintro ⟨hq, y, rfl, hk⟩
    obtain ⟨i, rfl⟩ := hr.superset hq
    exact ⟨i, hk, (he i).1.symm⟩

/-- **Every web belongs to a row.** -/
theorem exists_isRow (W : FramedWeb (𝓡∂ 2) S n) : ∃ (m : ℕ) (d : Fin m → Bool) (w : Fin m → Set S)
    (r : Fin m → ℝ) (G : (Fin m → Fin n) → StatedSLnSkein n o R v) (s : Fin m → Fin n),
    IsRow o v d w r G ∧ G s = StatedSLnSkein.mk o R v W := by
  obtain ⟨m, p, d, h⟩ := exists_hasEnds W
  obtain ⟨s, hs⟩ := h.exists_restate_eq
  exact ⟨m, d, fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1, fun i => (p i).2,
    fun s => StatedSLnSkein.mk o R v (h.restate s), s,
    ⟨W, p, h, ⟨fun i => rfl, fun i j _ => Iff.rfl⟩, fun s => rfl⟩,
    congrArg (StatedSLnSkein.mk o R v) hs⟩

/-- The ends of a web are on the boundary. -/
theorem HasEnds.fst_mem_boundary (h : HasEnds W p d) (i : ι) : (p i).1 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, he⟩ := h
  exact (he i).1 ▸ hr.subset (mem_range_self i)

/-- Different ends on one wall have different heights. -/
theorem HasEnds.snd_ne (h : HasEnds W p d) {i j : ι} (hij : i ≠ j)
    (hw : connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (p j).1) : (p i).2 ≠ (p j).2 := by
  have hb := h.fst_mem_boundary
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, he⟩ := h
  simp only [← (he _).1] at hb hw ⊢
  exact fun h2 => hij (hx (hp.2.2.2.2.2.2.1 _ _ (hb i) (hb j) hw h2))

/-- Different ends on one wall have different numbers. -/
theorem IsRow.ne (h : IsRow o v d w r G) {i j : ι} (hij : i ≠ j) (hw : w i = w j) : r i ≠ r j := by
  obtain ⟨W, p, hW, h1, -⟩ := h
  refine fun hr' => hW.snd_ne hij ((h1.1 i).trans (hw.trans (h1.1 j).symm)) ?_
  exact le_antisymm (not_lt.1 fun h3 => ((h1.2 j i hw.symm).1 h3).ne hr'.symm)
    (not_lt.1 fun h3 => ((h1.2 i j hw).1 h3).ne hr')

/-- The wall of an end is the wall of one of its points. -/
theorem IsRow.exists_wall (h : IsRow o v d w r G) (i : ι) :
    ∃ x ∈ (𝓡∂ 2).boundary S, w i = connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  obtain ⟨W, p, hW, h1, -⟩ := h
  exact ⟨(p i).1, hW.fst_mem_boundary i, (h1.1 i).symm⟩

end FurtherTheorems.SLnInjective
