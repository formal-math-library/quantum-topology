/-
The dual maps of the surfaces of an excision, on the manifolds of its crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.DualSurfaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Model

/-!
# Dual maps of an excision

Maps on the slices of a closed three-manifold make up a map of this manifold.  So the maps that are
dual to the surfaces of an excision give maps of the two manifolds of its crossing that are dual to
the collars.

## Main results

* `FurtherProofs.InstantonKnot.IsDivision.exists_isDual`: the dual map of a collar in one slice.
* `FurtherProofs.InstantonKnot.Excision.IsModel.exists_dual`,
  `FurtherProofs.InstantonKnot.Excision.IsModel.exists_dual'`: the dual maps of an excision.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot.Join (copy)
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.InstantonKnot

namespace IsDivision

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {ι : Type} {N : ι → FloerSlice}
  {a : ∀ i, (N i).Space → Y}

/-- Smooth maps of the slices make up a smooth map. -/
theorem exists_map (h : IsDivision o a) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ∀ i, (N i).Space → V} (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f i)) :
    ∃ g : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g ∧ ∀ i y, g (a i y) = f i y := by
  let q := Equiv.ofBijective _ h.bijective
  have hq (i) (y) : f (q.symm (a i y)).1 (q.symm (a i y)).2 = f i y :=
    congrArg (fun p : Σ i, (N i).Space => f p.1 p.2) (q.symm_apply_apply ⟨i, y⟩)
  refine ⟨fun x => f (q.symm x).1 (q.symm x).2, fun x => ?_, hq⟩
  obtain ⟨⟨i, y⟩, rfl⟩ := h.bijective.surjective x
  have h1 := h.isLocalDiffeomorph i y
  refine ((hf i).contMDiffAt.comp _ h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h1.localInverse_eventuallyEq_right] with x hx
  have h2 : a i (h1.localInverse x) = x := hx
  exact (congrArg (fun x => f (q.symm x).1 (q.symm x).2) h2.symm).trans (hq i _)

/-- **The dual map of a collar** in one slice is that of the slice there, and constant elsewhere. -/
theorem exists_isDual (h : IsDivision o a) {S S' : Type*} {i : ι} {θ : (N i).Space → ℂ}
    (hθ : IsCircleMap θ) {u : S × ℝ → (N i).Space} (hu : IsDual θ u) (e : S ≃ S')
    {v : S' × ℝ → Y} (hv : ∀ s x, v (e s, x) = a i (u (s, x))) :
    ∃ D : Y → ℂ, IsCircleMap D ∧ IsDual D v ∧ (∀ y, D (a i y) = θ y) ∧
      ∀ j ≠ i, ∀ y, D (a j y) = -1 := by
  classical
  let f (j : ι) : (N j).Space → ℂ := if hj : j = i then hj ▸ θ else fun _ => -1
  have hi : f i = θ := dif_pos rfl
  have hj (j) (hj : j ≠ i) : f j = fun _ => -1 := dif_neg hj
  obtain ⟨D, hD, hD'⟩ := h.exists_map (f := f) fun j => by
    rcases eq_or_ne j i with rfl | hji
    · rw [hi]
      exact hθ.contMDiff
    · rw [hj j hji]
      exact contMDiff_const
  have hDi (y) : D (a i y) = θ y := (hD' i y).trans (congrFun hi y)
  have hDj (j) (hji : j ≠ i) (y) : D (a j y) = -1 := (hD' j y).trans (congrFun (hj j hji) y)
  have h1 (y : Y) : ‖D y‖ = 1 := by
    obtain ⟨⟨j, y⟩, rfl⟩ := h.bijective.surjective y
    rcases eq_or_ne j i with rfl | hji
    · exact (congrArg norm (hDi y)).trans (hθ.norm_eq_one y)
    · simp only [hDj j hji, norm_neg, norm_one]
  refine ⟨D, ⟨hD, h1⟩, ⟨hD.continuous, h1, fun y => ?_, fun p => ?_, fun p => ?_⟩, hDi, hDj⟩
  · obtain ⟨⟨j, y⟩, rfl⟩ := h.bijective.surjective y
    have h2 : a j y ∈ range (fun p => v (p, 0)) ↔ ∃ s, a i (u (s, 0)) = a j y := by
      simp [mem_range, ← e.exists_congr_right, hv]
    refine Iff.trans ?_ h2.symm
    rcases eq_or_ne j i with rfl | hji
    · refine (hDi y).congr_left.trans ((hu.eq_one_iff y).trans (exists_congr fun s => ?_))
      exact ⟨congrArg (a j), fun h3 =>
        sigma_mk_injective (β := fun i => (N i).Space)
          (h.bijective.injective (a₁ := ⟨j, u (s, 0)⟩) (a₂ := ⟨j, y⟩) h3)⟩
    · refine iff_of_false ?_ fun ⟨s, hs⟩ => hji (congrArg Sigma.fst
        (h.bijective.injective (a₁ := ⟨i, u (s, 0)⟩) (a₂ := ⟨j, y⟩) hs)).symm
      simp only [hDj j hji]
      norm_num
  · obtain ⟨s, rfl⟩ := e.surjective p
    simpa only [hv, hDi] using hu.im_pos s
  · obtain ⟨s, rfl⟩ := e.surjective p
    simpa only [hv, hDi] using hu.im_neg s

end IsDivision

namespace Excision.IsModel

variable {A P B : FloerSlice} {E : Excision A.marked P.marked B.marked}
  {C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B}
  {e : E.S ≃ₜ C.Surface} (h : E.IsModel C e)
include h

/-- The dual maps on the old manifold. -/
theorem exists_dual : ∃ D : Bool → C.Source → ℂ, (∀ b, IsCircleMap (D b)) ∧
    (∀ b, IsDual (D b) fun p : C.Surface × ℝ => C.collar (copy b p.1, p.2)) ∧
    (∀ y, D true (C.slice (.inl ()) y) = E.dualLeft y) ∧
    (∀ y, D true (C.slice (.inr ()) y) = -1) ∧
    (∀ y, D false (C.slice (.inl ()) y) = -1) ∧
    ∀ y, D false (C.slice (.inr ()) y) = E.dualRight y := by
  obtain ⟨D, hD, hDd, h1, h2⟩ := C.isDivision.exists_isDual (i := .inl ())
    E.isOddSurface_left.toIsCircleMap E.isDual_left e.toEquiv
      (v := fun p => C.collar (copy true p.1, p.2)) h.collar_true
  obtain ⟨D', hD', hDd', h1', h2'⟩ := C.isDivision.exists_isDual (i := .inr ())
    E.isOddSurface_right.toIsCircleMap E.isDual_right e.toEquiv
      (v := fun p => C.collar (copy false p.1, p.2)) h.collar_false
  exact ⟨fun b => bif b then D else D', Bool.rec hD' hD, Bool.rec hDd' hDd, h1,
    h2 (.inr ()) (by simp), h2' (.inl ()) (by simp), h1'⟩

/-- The dual maps on the new manifold. -/
theorem exists_dual' : ∃ D : Bool → C.Target → ℂ, (∀ b, IsCircleMap (D b)) ∧
    (∀ b, IsDual (D b) fun p : C.Surface × ℝ => C.collar' (copy b p.1, p.2)) ∧
    (∀ y, D true (C.slice' () y) = E.dual y) ∧
    ∀ b, SameClassOn univ E.dual fun y => D b (C.slice' () y) := by
  have : CompactSpace E.S := e.symm.compactSpace
  have hE := E.isCrossGluing
  obtain ⟨θ, hθ, hθ', -⟩ := InstantonKnot.exists_isDual
    (hE.isReglued.isOpenEmbedding_target.comp (Topology.IsOpenEmbedding.inr.prodMap .id))
    hE.isLocalDiffeomorph_snd one_pos
  obtain ⟨D, hD, hDd, h1, -⟩ := C.isDivision'.exists_isDual (i := ())
    E.isOddSurface.toIsCircleMap E.isDual e.toEquiv
      (v := fun p => C.collar' (copy true p.1, p.2)) h.collar'_true
  obtain ⟨D', hD', hDd', h1', -⟩ := C.isDivision'.exists_isDual (i := ()) hθ' hθ e.toEquiv
      (v := fun p => C.collar' (copy false p.1, p.2)) h.collar'_false
  refine ⟨fun b => bif b then D else D', Bool.rec hD' hD, Bool.rec hDd' hDd, h1, Bool.rec ?_ ?_⟩
  · exact (funext h1' : _ = θ) ▸ E.sameClassOn_dual hθ
  · exact ⟨0, continuousOn_const, fun y _ => by simp [h1]⟩

end Excision.IsModel

end FurtherProofs.InstantonKnot
