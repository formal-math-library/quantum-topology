/-
The figure-eight triangulation with other quad types.
-/
import Canon.KnotResurgence.GluingRows
import Canon.Lemmas.KnotResurgence.FigureEightRows
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.Lemmas.TuraevViro.GluingExamples
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Neumann–Zagier matrices of the figure-eight triangulation

The matrices of the sources come from the triangulation with two tetrahedra after the choice of a
quad type in each, that is an even renumbering of its vertices, of the omitted edge and of a
peripheral simple closed curve.

## Main results

* `TuraevViro.GluedTetrahedra.CuspLoop.relabel`: a loop after renumbering.
* `TuraevViro.GluedTetrahedra.FigureEightQuads.isPeripheralCurve_relabel`: loops meeting each
  triangle once with a non-zero period are peripheral simple closed curves.
* `TuraevViro.GluedTetrahedra.FigureEightQuads.hasNeumannZagierRows_quad`: the rows for every
  quad type.
* `TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg`,
  `TuraevViro.GluedTetrahedra.FigureEightQuads.attached_standard`: the matrices in use.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {e : Perm T.Tet}
  {σ : T.Tet → Perm (Fin 4)}

/-- The side glued to a renamed side. -/
theorem neighbourSide_relabel (t : T.Tet) (b : Fin 4) :
    (T.relabel e σ).neighbourSide (e t) (σ t b) =
      T.relabelVertex e σ (T.neighbourSide t b) := by
  simp [neighbourSide]

/-- The gluing at a renamed side. -/
theorem gluingPerm_relabel (t : T.Tet) (b : Fin 4) :
    (T.relabel e σ).gluingPerm (e t) (σ t b) =
      σ (T.neighbourSide t b).1 * T.gluingPerm t b * (σ t)⁻¹ := by
  obtain ⟨⟨f, s⟩, hs⟩ := T.side.surjective (t, b)
  have hs' : (T.relabel e σ).side (f, s) = (e t, σ t b) := by simp [hs]
  simp only [neighbourSide, gluingPerm, ← hs, ← hs', Equiv.symm_apply_apply]
  have ht : t = (T.side (f, s)).1 := by rw [hs]
  subst ht
  cases s
  · simp
  · simp [relabelPerm, mul_assoc, ← Perm.inv_def]

namespace CuspLoop

variable (L : T.CuspLoop) (e σ)

/-- The loop in the new names. -/
@[reducible] def relabel : (T.relabel e σ).CuspLoop where
  n := L.n
  step i := (e (L.step i).1, σ (L.step i).1 * (L.step i).2)
  ideal_step i := by simpa using L.ideal_step i
  tet_step_succ i := by
    simp only [Perm.mul_apply, neighbourSide_relabel, ← L.tet_step_succ i]
    rfl
  vertex_step_succ i := by
    simp only [Perm.mul_apply, gluingPerm_relabel, ← L.tet_step_succ i, L.vertex_step_succ i]
    simp

variable {L e σ}

/-- The flux in the new names. -/
theorem flux_relabel (t : T.Tet) (a b : Fin 4) :
    (L.relabel e σ).flux (e t) (σ t a) (σ t b) = L.flux t a b := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ (c : Fin 4) (d : Fin 4), (e (L.step i).1 = e t ∧
      σ (L.step i).1 ((L.step i).2 0) = σ t a ∧ σ (L.step i).1 ((L.step i).2 d) = σ t c) ↔
      ((L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 d = c) := fun c d => by
    constructor
    · rintro ⟨h, h0, h1⟩
      obtain rfl := e.injective h
      exact ⟨rfl, (Equiv.injective _) h0, (Equiv.injective _) h1⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  simp only [Perm.mul_apply, key]

open Classical in
/-- The corner counts in the new names. -/
theorem cornerCount_relabel (hσ : ∀ t, Perm.sign (σ t) = 1) (t : T.Tet) (j : Fin 3) :
    (L.relabel e σ).cornerCount (e t) (relabelType (σ t) j) = L.cornerCount t j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (leadingEdge (σ (L.step i).1 * (L.step i).2)).parameterIndex =
      relabelType (σ (L.step i).1) (leadingEdge (L.step i).2).parameterIndex :=
    parameterIndex_image _ _ _ (by simp [leadingEdge, image_insert, image_singleton])
  have key : (e (L.step i).1 = e t ∧
      (leadingEdge (σ (L.step i).1 * (L.step i).2)).parameterIndex = relabelType (σ t) j) ↔
      ((L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j) := by
    constructor
    · rintro ⟨h, h1⟩
      obtain rfl := e.injective h
      exact ⟨rfl, (relabelType_bijective _).1 (hp.symm.trans h1)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, hp⟩
  simp only [key, Perm.sign_mul, hσ, one_mul]

end CuspLoop

/-- A boundary in the new names is one in the old names. -/
theorem mem_peripheralBoundaries_of_relabel (hσ : ∀ t, Perm.sign (σ t) = 1)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (h : φ ∈ (T.relabel e σ).peripheralBoundaries) :
    (fun t a b => φ (e t) (σ t a) (σ t b)) ∈ T.peripheralBoundaries := by
  classical
  obtain ⟨u, rfl⟩ := h
  refine ⟨u ∘ T.relabelCuspVertex e σ, ?_⟩
  funext t a b
  have hw : ∀ c d, (T.relabel e σ).vertexWeight u (e t) (σ t c) (σ t d) =
      T.vertexWeight (u ∘ T.relabelCuspVertex e σ) t c d := by
    intro c d
    simp only [vertexWeight]
    by_cases hcd : c = d
    · subst hcd; simp
    · rw [dif_pos hcd, dif_pos ((σ t).injective.ne hcd)]
      rfl
  simp only [sideFlux]
  refine Finset.sum_equiv (Equiv.mulLeft (σ t)) (fun π => ?_) fun π _ => ?_
  · simp [Perm.sign_mul, hσ, Perm.mul_apply]
  · simp [Perm.mul_apply, hw]

/-- Even renumberings keep one cusp. -/
theorem IsOneCusped.relabel (h : T.IsOneCusped) (hσ : ∀ t, Perm.sign (σ t) = 1) :
    (T.relabel e σ).IsOneCusped := by
  obtain ⟨ho, ⟨x, hx⟩, hcard, -⟩ := h
  have ho' : (T.relabel e σ).IsOrientedIdeal := by
    refine ⟨fun t a => ho.1 _ _, fun f => ?_⟩
    show Perm.sign (σ _ * T.perm f * (σ _)⁻¹) = -1
    simp [hσ, ho.2 f]
  refine ⟨ho', ⟨T.relabelVertex e σ x, fun y => ?_⟩, ?_, ho'.not_hasReversedEdge⟩
  · obtain ⟨y, rfl⟩ := (T.relabelVertex e σ).surjective y
    exact Quot.eqvGen_exact (congrArg (T.relabelCusp e σ) (Quot.eqvGen_sound (hx y)))
  · exact (Fintype.card_congr (T.relabelEdge e σ)).symm.trans hcard

namespace FigureEightQuads

open IdealExamples FigureEightCusp
open IndexExamples (periods figureEightCuspEquiv figureEightVertexEquiv sideFlux_vertexWeight)

/-- The even renumberings that fix the first vertex and turn the three quad types. -/
@[reducible] def shift : Fin 3 → Perm (Fin 4) :=
  ![1, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide),
    ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)]

/-- The renumberings are even, and the type `j` becomes `j - k`. -/
theorem shift_spec (k : Fin 3) :
    Perm.sign (shift k) = 1 ∧ ∀ j, relabelType (shift k) j = j - k := by
  revert k; decide +kernel

/-- The figure-eight triangulation with the quad types `k`. -/
@[reducible] def quad (k : Bool → Fin 3) :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
  figureEight.relabel 1 fun t => shift (k t)

/-- The figure-eight triangulation has one cusp. -/
theorem isOneCusped_standard : figureEight.IsOneCusped := by
  refine ⟨isOrientedIdeal_figureEight, ⟨(false, 0), fun y => Quot.eqvGen_exact
    (figureEightCuspEquiv.injective (Subsingleton.elim _ _))⟩, card_edges_figureEight,
    isOrientedIdeal_figureEight.not_hasReversedEdge⟩

/-- So it has with any quad types. -/
theorem isOneCusped_quad (k : Bool → Fin 3) : (quad k).IsOneCusped :=
  isOneCusped_standard.relabel fun t => (shift_spec (k t)).1

/-- Boundaries on the cusp of the figure-eight knot have no periods. -/
theorem periods_eq_zero {φ : Bool → Fin 4 → Fin 4 → ℤ}
    (h : φ ∈ figureEight.peripheralBoundaries) : periods φ = 0 := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → ℤ, u = fun v => w (figureEightVertexEquiv v) :=
    ⟨u ∘ figureEightVertexEquiv.symm, by simp⟩
  simp only [periods, sideFlux_vertexWeight]
  show ((-((w 2 - w 1) + (w 3 - w 2) + (w 1 - w 0) + (w 0 - w 3)) : ℤ),
    (-(w 0 - w 0) : ℤ)) = (0, 0)
  simp only [Prod.mk.injEq]
  omega

/-- A loop that meets each triangle once and has a period is a peripheral simple closed curve. -/
theorem isPeripheralCurve_of_periods {L : figureEight.CuspLoop}
    (hinj : Function.Injective fun i => ((L.step i).1, (L.step i).2 0))
    (hp : periods L.flux ≠ 0) : L.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := L.exists_isRealization
  exact ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective hinj hγ⟩,
    fun h => hp (periods_eq_zero h)⟩

/-- So it is with any quad types. -/
theorem isPeripheralCurve_relabel (k : Bool → Fin 3) {L : figureEight.CuspLoop}
    (hinj : Function.Injective fun i => ((L.step i).1, (L.step i).2 0))
    (hp : periods L.flux ≠ 0) :
    (L.relabel 1 fun t => shift (k t)).IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := (L.relabel 1 fun t => shift (k t)).exists_isRealization
  have hinj' : Function.Injective fun i : Fin (L.n + 1) =>
      (((L.relabel 1 fun t => shift (k t)).step i).1,
        ((L.relabel 1 fun t => shift (k t)).step i).2 0) := fun i j h => by
    obtain ⟨ht, hv⟩ := Prod.mk.inj h
    change shift (k (L.step i).1) ((L.step i).2 0) = shift (k (L.step j).1) ((L.step j).2 0) at hv
    rw [show (L.step i).1 = (L.step j).1 from ht] at hv
    exact hinj (Prod.ext ht ((Equiv.injective _) hv))
  refine ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective hinj' hγ⟩,
    fun h => hp (periods_eq_zero ?_)⟩
  have h' := mem_peripheralBoundaries_of_relabel (T := figureEight) (e := 1)
    (σ := fun t => shift (k t)) (fun t => (shift_spec (k t)).1) h
  have e : (fun t a b => (L.relabel 1 fun t => shift (k t)).flux ((1 : Perm Bool) t)
      (shift (k t) a) (shift (k t) b)) = L.flux := funext fun t => funext fun a => funext fun b =>
    CuspLoop.flux_relabel (T := figureEight) (L := L) (e := 1) (σ := fun t => shift (k t)) t a b
  rw [← e]
  exact h'

/-- The incidence numbers of the first (`false`) and second edge. -/
@[reducible] def rowTable (b t : Bool) : Fin 3 → ℕ :=
  if b then (if t then ![1, 2, 0] else ![0, 1, 2]) else (if t then ![1, 0, 2] else ![2, 1, 0])

/-- The edges of `quad k`, the first at `false`. -/
def quadEdge (k : Bool → Fin 3) : Bool ≃ (quad k).Edge :=
  edgeRows.trans (figureEight.relabelEdge 1 fun t => shift (k t))

/-- The incidence numbers with the quad types `k`. -/
theorem edgeCount_quad (k : Bool → Fin 3) (b t : Bool) (j : Fin 3) :
    (quad k).edgeCount (quadEdge k b) t j = rowTable b t (j + k t) := by
  have h := incidence_relabel (T := figureEight) (e := 1) (σ := fun t => shift (k t))
    (edgeRows b) t (j + k t)
  rw [(shift_spec (k t)).2, add_sub_cancel_right] at h
  simp only [incidence, Nat.cast_inj] at h
  refine h.trans ?_
  cases b
  · exact (edgeCount_figureEight t _).1.trans (by cases t <;> rfl)
  · exact (edgeCount_figureEight t _).2.trans (by cases t <;> rfl)

/-- The corner counts with the quad types `k`. -/
theorem cornerCount_quad (k : Bool → Fin 3) (L : figureEight.CuspLoop) (t : Bool) (j : Fin 3) :
    (L.relabel 1 fun t => shift (k t)).cornerCount t j = L.cornerCount t (j + k t) := by
  rw [← L.cornerCount_relabel (e := 1) (σ := fun t => shift (k t))
    (fun t => (shift_spec (k t)).1) t (j + k t), (shift_spec (k t)).2, add_sub_cancel_right]
  rfl

/-- The rows of the quad types `k` with the row of the edge `r i₀` given to the loop. -/
theorem hasNeumannZagierRows_quad (k : Bool → Fin 3) (L : figureEight.CuspLoop) {ι : Type*}
    (tet : ι ≃ Bool) (r : ι ≃ Bool) (i₀ : ι) (A B : Matrix ι ι ℤ) (ν : ι → ℤ)
    (hedge : ∀ i, i ≠ i₀ → (∀ j,
      A i j = (rowTable (r i) (tet j) (k (tet j)) : ℤ) - rowTable (r i) (tet j) (1 + k (tet j)) ∧
        B i j = (rowTable (r i) (tet j) (2 + k (tet j)) : ℤ) -
          rowTable (r i) (tet j) (1 + k (tet j))) ∧
      ν i = 2 - (rowTable (r i) false (1 + k false) + rowTable (r i) true (1 + k true) : ℤ))
    (hloop : (∀ j, A i₀ j = L.cornerCount (tet j) (k (tet j)) -
        L.cornerCount (tet j) (1 + k (tet j)) ∧
      B i₀ j = L.cornerCount (tet j) (2 + k (tet j)) -
        L.cornerCount (tet j) (1 + k (tet j))) ∧
      ν i₀ = -(L.cornerCount false (1 + k false) + L.cornerCount true (1 + k true))) :
    (quad k).HasNeumannZagierRows tet (L.relabel 1 fun t => shift (k t)) A B ν := by
  refine ⟨r.trans (quadEdge k), i₀, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · simp only [Equiv.trans_apply, edgeCount_quad, zero_add]
    exact ⟨(hedge i hi).1, (hedge i hi).2.trans (by rw [Fintype.sum_bool]; ring)⟩
  · rintro rfl
    simp only [cornerCount_quad, zero_add]
    exact ⟨hloop.1, hloop.2.trans (by rw [Fintype.sum_bool]; ring)⟩

/-- The short loop has a period and meets each of its triangles once. -/
theorem shortLoop_spec :
    Function.Injective (fun i => ((shortLoop.step i).1, (shortLoop.step i).2 0)) ∧
      periods shortLoop.flux ≠ 0 := by
  refine ⟨by decide +kernel, ?_⟩
  simp +decide [periods, CuspLoop.flux, Fin.sum_univ_succ]

/-- The short loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_shortLoop : shortLoop.IsPeripheralCurve :=
  isPeripheralCurve_of_periods shortLoop_spec.1 shortLoop_spec.2

/-- The circle around the end of an edge bounds on the cusp. -/
theorem flux_linkingLoop_mem :
    (linkingLoop true).flux ∈ figureEight.peripheralBoundaries := by
  refine ⟨fun v => if figureEightVertexEquiv v = 0 then -1 else 0, ?_⟩
  funext t a b
  refine (sideFlux_vertexWeight (fun w : Fin 4 => if w = 0 then (-1 : ℤ) else 0) t a b).trans ?_
  cases t <;> fin_cases a <;> fin_cases b <;>
    simp +decide [CuspLoop.flux, Fin.sum_univ_succ, IndexExamples.sideStart, IndexExamples.sideEnd]

/-- The short loop run backwards. -/
@[reducible] def shortLoopBack : figureEight.CuspLoop where
  n := 1
  step := ![(true, ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)),
    (false, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A loop through eight of the triangles. -/
@[reducible] def eightLoop : figureEight.CuspLoop where
  n := 7
  step := ![(true, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (false, ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)),
    (true, ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)),
    (false, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    (true, ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)),
    (false, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (true, ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)),
    (false, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Both have periods and meet each of their triangles once. -/
theorem loops_spec :
    (Function.Injective (fun i => ((shortLoopBack.step i).1, (shortLoopBack.step i).2 0)) ∧
      periods shortLoopBack.flux ≠ 0) ∧
    Function.Injective (fun i => ((eightLoop.step i).1, (eightLoop.step i).2 0)) ∧
      periods eightLoop.flux ≠ 0 := by
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩ <;>
    simp +decide [periods, CuspLoop.flux, Fin.sum_univ_succ]

/-- The quad types of the sources. -/
@[reducible] def sourceQuads (t : Bool) : Fin 3 := if t then 1 else 2

/-- With the standard quad types, the first edge and the meridian. -/
theorem attached_standard :
    IsAttachedToTriangulation
      (Matrix.of (fun i _ => if i then -1 else 1) : Matrix Bool Bool ℤ)
      (Matrix.of fun i j => if i then (if j then -1 else 0) else if j then 2 else -1)
      (fun i => if i then -1 else 1) := by
  refine ⟨_, inferInstance, quad fun _ => 0, Equiv.refl Bool,
    shortLoop.relabel 1 fun _ => shift 0, isOneCusped_quad _,
    isPeripheralCurve_relabel (fun _ => 0) shortLoop_spec.1 shortLoop_spec.2,
    hasNeumannZagierRows_quad (fun _ => 0) shortLoop (Equiv.refl Bool) (Equiv.refl Bool) true _ _ _
      ?_ ?_⟩
  · intro i hi; cases i <;> simp +decide at hi ⊢
  · simp [cornerCount_shortLoop]

/-- The matrices of Dimofte and Garoufalidis for the figure-eight knot. -/
theorem attached_dg : IsAttachedToTriangulation (!![2, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; 1, 0] ![2, 1] := by
  refine ⟨_, inferInstance, quad sourceQuads, finTwoEquiv,
    shortLoop.relabel 1 fun t => shift (sourceQuads t), isOneCusped_quad _,
    isPeripheralCurve_relabel sourceQuads shortLoop_spec.1 shortLoop_spec.2,
    hasNeumannZagierRows_quad sourceQuads shortLoop finTwoEquiv
      (finTwoEquiv.trans (Equiv.swap false true)) 1 _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [cornerCount_shortLoop]

/-- The same with the meridian run backwards. -/
theorem attached_dg_back : IsAttachedToTriangulation (!![2, 2; -1, -1] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; -1, 0] ![2, -1] := by
  refine ⟨_, inferInstance, quad sourceQuads, finTwoEquiv,
    shortLoopBack.relabel 1 fun t => shift (sourceQuads t), isOneCusped_quad _,
    isPeripheralCurve_relabel sourceQuads loops_spec.1.1 loops_spec.1.2,
    hasNeumannZagierRows_quad sourceQuads shortLoopBack finTwoEquiv
      (finTwoEquiv.trans (Equiv.swap false true)) 1 _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [CuspLoop.cornerCount, Fin.forall_fin_two, Fin.sum_univ_succ]

/-- The second edge and the longer loop. -/
theorem attached_eight : IsAttachedToTriangulation (!![2, 2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; -2, 2] ![2, 0] := by
  refine ⟨_, inferInstance, quad sourceQuads, finTwoEquiv,
    eightLoop.relabel 1 fun t => shift (sourceQuads t), isOneCusped_quad _,
    isPeripheralCurve_relabel sourceQuads loops_spec.2.1 loops_spec.2.2,
    hasNeumannZagierRows_quad sourceQuads eightLoop finTwoEquiv
      (finTwoEquiv.trans (Equiv.swap false true)) 1 _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [CuspLoop.cornerCount, Fin.forall_fin_two, Fin.sum_univ_succ]

/-- A choice of quad types with a singular `B`. -/
theorem attached_singular : IsAttachedToTriangulation (!![1, -2; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ)
    !![-1, -1; 0, 0] ![-1, 0] := by
  refine ⟨_, inferInstance, quad fun t => if t then 1 else 0, finTwoEquiv,
    shortLoop.relabel 1 fun t => shift (if t then 1 else 0), isOneCusped_quad _,
    isPeripheralCurve_relabel (fun t => if t then 1 else 0) shortLoop_spec.1 shortLoop_spec.2,
    hasNeumannZagierRows_quad (fun t => if t then 1 else 0) shortLoop finTwoEquiv finTwoEquiv 1
      _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [cornerCount_shortLoop]

end FigureEightQuads

end TuraevViro.GluedTetrahedra

end
