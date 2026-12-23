/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EndRows
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Lemmas.Skein.SLnCut.CapRemoval

/-!
# Trivial arcs at a wall

A trivial arc at a boundary point, with all states at its two ends, is the unit up to invertible
factors if the states are conjugate, and zero otherwise.

## Main results

* `FurtherTheorems.SLnInjective.exists_trivialArc`: the row of a trivial arc.
-/

open Set Skein Skein.WebPicture Skein.WallTangle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- The empty web leaves every half-disc free. -/
theorem isBase_empty (o : Manifold.Orientation (𝓡∂ 2) S) (n : ℕ) (hψ : IsOrientedHalfDisc o ψ) :
    IsBase o ψ id n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0 Fin.elim0 where
  param := ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0,
    fun j => j.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  halfDisc := hψ
  height := ⟨contDiff_id, fun x => by simp⟩
  loc_injective i := i.elim0
  pos i := i.elim0
  lt_half i := i.elim0
  germ i := i.elim0
  edge_mem_box j := j.elim0
  window_mem_box i := i.elim0
  circle_notMem_box i := i.elim0
  height_notMem x := x.1.elim0

/-- The height of the first end of an arc that goes upwards if `b`. -/
def firstHeight (b : Bool) : ℝ :=
  bif b then -1 / 2 else 1 / 2

/-- The arc in a half-disc between the heights `-1/2` and `1/2`, from the lower to the higher end if
`b`, with the states `s` at these ends. -/
def arcData (b : Bool) (s : Fin 2 → Fin n) : Data n 0 1 :=
  turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0 Fin.elim0 (firstHeight b)
    (-firstHeight b) (firstHeight b) (-firstHeight b) Fin.elim0 (s (bif b then 0 else 1))
    (s (bif b then 1 else 0))

/-- The ends are at the distance `1/2` from the height zero. -/
theorem abs_firstHeight (b : Bool) : |firstHeight b| = 1 / 2 := by
  cases b <;> norm_num [firstHeight, abs_div]

/-- The two ends have different heights. -/
theorem firstHeight_ne (b : Bool) : firstHeight b ≠ -firstHeight b := by
  cases b <;> norm_num [firstHeight]

/-- The arc is a tangle. -/
theorem isTangle_arcData (b : Bool) (s : Fin 2 → Fin n) :
    IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0 (arcData b s) := by
  have h1 : |firstHeight b| ≤ 3 := (abs_firstHeight b).trans_le (by norm_num)
  have h2 : |-firstHeight b| ≤ 3 := (abs_neg _).trans_le h1
  refine isTangle_turn (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) h1 h2 h1 h2
    (firstHeight_ne b) (fun i => i.elim0) fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  · exact absurd hij (firstHeight_ne b)
  · exact absurd hij.symm (firstHeight_ne b)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends of the arc in the surface. -/
theorem proj_endFrame_arcData (ψ : EuclideanHalfSpace 2 → S) (b c : Bool) (s : Fin 2 → Fin n) :
    (endFrame (plugEdge ψ id
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0 (arcData b s)) ((0 : Fin 1), c)).proj =
      Prod.map ψ id (modelPoint (!₂[0, bif c then -firstHeight b else firstHeight b],
        bif c then -firstHeight b else firstHeight b)) := by
  refine congrArg (fun q => Prod.map ψ id (modelPoint q)) ?_
  cases c
  · show turnPoint _ _ _ _ (3 * 0 - 3 / 2) = _
    rw [show (3 * 0 - 3 / 2 : ℝ) = -3 / 2 by norm_num, turnPoint_start]
    rfl
  · show turnPoint _ _ _ _ (3 * 1 - 3 / 2) = _
    rw [show (3 * 1 - 3 / 2 : ℝ) = 3 / 2 by norm_num, turnPoint_end]
    rfl

/-- **The row of a trivial arc.**  The first end is the lower one; it is a tail if `b`. -/
theorem exists_trivialArc {R : Type*} [CommRing R] {v : Rˣ} (hn : 0 < n) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) (b : Bool) :
    ∃ A : (Fin 2 → Fin n) → StatedSLnSkein n o R v,
      IsRow o v ![b, !b] (fun _ => connectedComponentIn ((𝓡∂ 2).boundary S) x) ![0, 1] A ∧
        ∃ u : Fin n → Rˣ, ∀ s, A s = if s 0 = (s 1).rev then (u (s 0) : R) • 1 else 0 := by
  obtain ⟨ψ, hψ, rfl, -⟩ := exists_isOrientedHalfDisc_subset o hx Filter.univ_mem
  have hB := isBase_empty o n hψ
  refine ⟨fun s => StatedSLnSkein.mk o R v (hB.plug Fin.elim0 (isTangle_arcData b s)), ?_,
    fun k => SLnSkein.wallConst v k, fun s => ?_⟩
  · set y : Fin 2 → ℝ := ![-1 / 2, 1 / 2] with hy
    have h1 : ∀ i, (bif !(![b, !b] i) then -firstHeight b else firstHeight b) = y i := fun i => by
      fin_cases i <;> cases b <;> norm_num [firstHeight, hy]
    set s₀ : Fin 2 → Fin n := fun _ => ⟨0, hn⟩
    set e := plugEdge ψ id
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0 (arcData b s₀)
    have h2 : ∀ i, (endFrame e ((0 : Fin 1), !(![b, !b] i))).proj =
        Prod.map ψ id (modelPoint (!₂[0, y i], y i)) := fun i => by
      rw [← h1 i]
      exact proj_endFrame_arcData ψ b _ s₀
    have h3 : ∀ i, (Prod.map ψ id (modelPoint (!₂[0, y i], y i))).1 ∈ (𝓡∂ 2).boundary S := fun i =>
      (wallChart_mem_boundary_iff (f := id) hψ le_rfl).2 rfl
    have h4 : ∀ (b : Bool) (x : Fin 1 × Bool), ∃ i, ((0 : Fin 1), !(![b, !b] i)) = x := by decide
    have h4' : ∀ b i j, ((0 : Fin 1), !(![b, !b] i)) = ((0 : Fin 1), !(![b, !b] j)) → i = j := by
      decide
    have h5 : HasEnds (hB.plug Fin.elim0 (isTangle_arcData b s₀))
        (fun i => Prod.map ψ id (modelPoint (!₂[0, y i], y i))) ![b, !b] := by
      refine ⟨_, _, _, e, _, fun i => ((0 : Fin 1), !(![b, !b] i)),
        hB.isWebParam_plug (isTangle_arcData b s₀), rfl, rfl, rfl, ?_, ?_, fun i => ⟨h2 i, ?_⟩⟩
      · exact fun i j => h4' b i j
      · refine Subset.antisymm ?_ fun x _ => h4 b x
        rintro _ ⟨i, rfl⟩
        show (endFrame e ((0 : Fin 1), !(![b, !b] i))).proj.1 ∈ (𝓡∂ 2).boundary S
        rw [h2 i]
        exact h3 i
      · exact (Bool.not_not _).symm
    refine ⟨_, _, h5, ⟨fun i => connectedComponentIn_wallChart hψ rfl, fun i j _ => ?_⟩,
      fun s => ?_⟩
    · show y i < y j ↔ _
      fin_cases i <;> fin_cases j <;> norm_num [hy]
    · have h6 : ∀ i, plugState (Fin.elim0 : Fin 0 → Bool → Fin n) (Fin.elim0 : Fin 0 → Fin 0 × Bool)
          (arcData b s) (0 : Fin 1) (!(![b, !b] i)) = s i := fun i => by
        fin_cases i <;> cases b <;> rfl
      refine congrArg (StatedSLnSkein.mk o R v) (FramedWeb.ext rfl rfl (funext fun k => Set.ext
        fun q => ?_))
      constructor
      · rintro ⟨hq, x, rfl, hk⟩
        obtain ⟨i, rfl⟩ := h4 b x
        exact ⟨i, (h6 i).symm.trans hk, (h2 i).symm⟩
      · rintro ⟨i, hk, rfl⟩
        exact ⟨h3 i, ((0 : Fin 1), !(![b, !b] i)), h2 i, (h6 i).trans hk⟩
  · have h1 : |firstHeight b| ≤ 3 := (abs_firstHeight b).trans_le (by norm_num)
    have h2 : |-firstHeight b| ≤ 3 := (abs_neg _).trans_le h1
    have h3 := isTangle_level (side := fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2)
      (line := Fin.elim0) (a := Fin.elim0) (h := Fin.elim0) (st := (Fin.elim0 : Fin 0 → Fin n))
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    have h4 := hB.mk_plug_turn_neg (R := R) (v := v) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) h1 h2 h1 h2 (firstHeight_ne b) (firstHeight_ne b)
      Iff.rfl (fun i => i.elim0) (fun i => i.elim0) (isTangle_arcData b s) h3
    have h5 : hB.plug Fin.elim0 h3 = ∅ := by
      refine FramedWeb.ext ?_ ?_ ?_
      · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
        rcases hx with hx | hx <;> obtain ⟨i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0
      · exact eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
      · exact funext fun k => eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
    have h6 : StatedSLnSkein.mk o R v (∅ : FramedWeb (𝓡∂ 2) S n) = 1 :=
      (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    refine h4.trans ?_
    rw [h5, h6]
    cases b <;> norm_num [firstHeight, capWeight]

end FurtherTheorems.SLnInjective
