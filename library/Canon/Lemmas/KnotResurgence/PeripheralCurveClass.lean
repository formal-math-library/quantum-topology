/-
The homology class of the simple curve of a cusp loop.
-/
import Canon.KnotResurgence.PeripheralCurve
import Canon.Lemmas.Checks.CuspTriangulation.Homology
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.ChordDisplacement
import Canon.Lemmas.KnotResurgence.SymplecticProperty

/-!
# Peripheral simple closed curves

A simple curve of a loop is a singular cycle on the boundary, and the flux of the loop is its class.
So the loop is that of a peripheral simple closed curve exactly when it has a simple curve that
bounds no chain of the boundary.

## Main results

* `TuraevViro.GluedTetrahedra.CuspLoop.isPeripheralCurve_iff_not_bounds`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop AlgebraicTopology
open SpineCalculus SpineCalculus.Peripheral
open scoped unitInterval

universe u

namespace SpineCalculus

/-- **The class of a subdivided curve** is the sum of the classes of its parts. -/
theorem sum_chainClass_seg {X : Type u} [TopologicalSpace X] {S : Set X} {g : C(ℝ, X)}
    (hg : ∀ t, g t ∈ S) (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        chainClass S (Finsupp.single (SingularSimplex.seg g (u i) (u (i + 1))) 1) =
      chainClass S (Finsupp.single (SingularSimplex.seg g (u 0) (u n)) 1) := by
  have hadd (P Q R : ℝ) : chainClass S (Finsupp.single (SingularSimplex.seg g P Q) 1) +
      chainClass S (Finsupp.single (SingularSimplex.seg g Q R) 1) =
        chainClass S (Finsupp.single (SingularSimplex.seg g P R) 1) := by
    have h := chainClass_faces (S := S) (SingularSimplex.tri g P Q R) fun z => by
      rw [SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      exact hg _
    rwa [SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri,
      add_comm] at h
  induction n with
  | zero => exact (left_eq_add.1 (hadd (u 0) (u 0) (u 0)).symm).symm
  | succ n ih => rw [Finset.sum_range_succ, ih, hadd]

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The class of a segment on a side is that of the segment glued to it. -/
theorem segmentClass_eq_of_glued {t t' : T.Tet} {a a' b : Fin 4} (ht : (T.neighbourSide t b).1 = t')
    (ha : T.gluingPerm t b a = a') {x y : trianglePoints a} {x' y' : trianglePoints a'}
    (hx0 : x.1 b = 0) (hy0 : y.1 b = 0) (hx : x'.1 = x.1 ∘ (T.gluingPerm t b).symm)
    (hy : y'.1 = y.1 ∘ (T.gluingPerm t b).symm) :
    segmentClass T t a x y = segmentClass T t' a' x' y' := by
  subst ht ha
  exact segmentClass_gluing t b a x y x' y' hx0 hy0 hx hy

end SpineCalculus

namespace TuraevViro.GluedTetrahedra.CuspLoop

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.CuspLoop}

/-- Each step of a simple curve is a straight segment of its triangle. -/
theorem SimpleCurve.seg_eq (C : L.SimpleCurve) (i : Fin (L.n + 1)) :
    SingularSimplex.seg C.path.extend ((i : ℕ) / (L.n + 1)) (((i : ℕ) + 1 : ℕ) / (L.n + 1)) =
      triangleSimplex T (L.step i).1 ((L.step i).2 0)
        ![chordDot (L.step i).2 (C.entry i) (C.exit i) 0,
          chordDot (L.step i).2 (C.entry i) (C.exit i) 1] := by
  refine SingularSimplex.ext_toMap fun z => ?_
  have hz : z 0 = 1 - z 1 := eq_sub_of_add_eq (stdSimplex.add_eq_one z)
  set s : I := ⟨z 1, SingularSimplex.coord_one_mem z⟩ with hs
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    triangleSimplex, SingularSimplex.toMap_ofMap]
  have h1 : SingularSimplex.affine ![((i : ℕ) : ℝ) / (L.n + 1), (((i : ℕ) + 1 : ℕ) : ℝ) / (L.n + 1)]
      z = time (L := L) i s := by
    rw [SingularSimplex.affine_pair]
    simp only [time, hs, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : affineIn ![chordDot (L.step i).2 (C.entry i) (C.exit i) 0,
      chordDot (L.step i).2 (C.entry i) (C.exit i) 1] z =
        chordDot (L.step i).2 (C.entry i) (C.exit i) s := by
    refine Subtype.ext (funext fun d => ?_)
    obtain ⟨k, rfl⟩ := (L.step i).2.surjective d
    show SingularSimplex.affine (fun j => (![chordDot (L.step i).2 (C.entry i) (C.exit i) 0,
      chordDot (L.step i).2 (C.entry i) (C.exit i) 1] j).1) z _ = _
    rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
    fin_cases k <;> simp [chordDot, chordPoint, hz, hs] <;> ring
  calc C.path.extend _ = C.path (time i s) := by rw [h1, Path.extend_apply _ (time i s).2]
    _ = _ := C.apply_time i s
    _ = chordSpot L C.entry C.exit i s := (chordSpot_eq L C.entry C.exit i s).symm
    _ = triangleMap T _ _ _ := congrArg (triangleMap T (L.step i).1 ((L.step i).2 0)) h2.symm

/-- **The class of a simple curve is the flux of its loop.** -/
theorem SimpleCurve.chainClass_path (hI : ∀ t a, T.ideal t a) (C : L.SimpleCurve) :
    chainClass T.truncationSurface (Finsupp.single (SingularSimplex.ofPath C.path) 1) =
      chainClass T.truncationSurface (T.peripheralChain (ContinuousMap.id M) L.flux) := by
  classical
  have hmem : ∀ t, C.path.extend t ∈ T.truncationSurface := fun t => by
    obtain ⟨r, hr⟩ := C.path.extend_range ▸ Set.mem_range_self (f := C.path.extend) t
    obtain ⟨i, s, rfl⟩ := exists_time_eq L r
    rw [← hr, C.apply_time, ← chordSpot_eq]
    exact surfaceMap_mem _ (hI _ _)
  let x (i : Fin (L.n + 1)) := chordDot (L.step i).2 (C.entry i) (C.exit i)
  let m (i : Fin (L.n + 1)) := midDot ((L.step i).2 0)
  let cls (i : Fin (L.n + 1)) := segmentClass T (L.step i).1 ((L.step i).2 0)
  have hglue : ∀ i, cls i (m i ((L.step i).2 3)) (x i 1) =
      cls (i + 1) (m (i + 1) ((L.step (i + 1)).2 2)) (x (i + 1) 0) := fun i => by
    refine segmentClass_eq_of_glued (congrArg Prod.fst (L.tet_step_succ i)).symm
      (L.vertex_step_succ i).symm (midDot_apply_apex ((L.step i).2.injective.ne (by decide)))
      (by simp [x, chordDot, chordPoint]) ?_
      (chordPoint_zero_eq _ _ _ (L.gluingPerm_step_three i).symm (L.vertex_step_succ i)
        (C.entry_succ i))
    have h (g : Equiv.Perm (Fin 4)) {a b a' b' : Fin 4} (ha : a' = g a) (hb : b' = g b) :
        (midDot a' b').1 = (midDot a b).1 ∘ g.symm := by rw [ha, hb, midDot_map]
    exact h _ (L.vertex_step_succ i) (L.gluingPerm_step_three i).symm
  have hstep : ∀ i, cls i (x i 0) (x i 1) =
      spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) +
        cls i (m i ((L.step i).2 3)) (x i 1) -
      (spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 2) +
        cls i (m i ((L.step i).2 2)) (x i 0)) := fun i => by
    simp only [cls, m, spoke, segmentClass_add hI]
    rw [eq_sub_iff_add_eq, add_comm, segmentClass_add hI]
  have hsum := sum_chainClass_seg hmem (fun i => (i : ℝ) / (L.n + 1)) (L.n + 1)
  rw [← Fin.sum_univ_eq_sum_range fun i => chainClass T.truncationSurface (Finsupp.single
    (SingularSimplex.seg C.path.extend ((i : ℝ) / (L.n + 1)) (((i + 1 : ℕ) : ℝ) / (L.n + 1))) 1)]
    at hsum
  simp only [C.seg_eq] at hsum
  have hflux : chainClass T.truncationSurface (T.peripheralChain (ContinuousMap.id M) L.flux) =
      ∑ i, (spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) -
        spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)) := by
    rw [chainClass_peripheralChain hI, L.flux_eq_loopFlux]
    simp only [← Fintype.sum_prod_type']
    simp only [loopFlux, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [sub_smul, Finset.sum_sub_distrib, exitSide, entrySide]
  have hrot := Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i =>
    cls i (m i ((L.step i).2 2)) (x i 0)
  simp only [Equiv.coe_addRight, ← hglue] at hrot
  have htot : ∑ i, cls i (x i 0) (x i 1) =
      ∑ i, (spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) -
        spoke T (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)) := by
    simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, hrot]
    abel
  rw [hflux, ← htot]
  refine Eq.trans ?_ hsum.symm
  rw [SingularSimplex.ofPath]
  congr 4
  · simp
  · push_cast
    field_simp

/-- **Peripheral simple closed curves.**  A loop is that of a peripheral simple closed curve exactly
when it has a simple curve that does not bound in the boundary of the manifold. -/
theorem isPeripheralCurve_iff_not_bounds (hT : T.IsTorusCusped) :
    L.IsPeripheralCurve ↔ ∃ (x : M) (γ : Path x x), L.IsSimpleRealization γ ∧
      ¬∃ z ∈ singularChainsIn M T.truncationSurface 2,
        Finsupp.single (SingularSimplex.ofPath γ) 1 = singularChainBoundary M 2 z := by
  have key {x : M} {γ : Path x x} (h : L.IsSimpleRealization γ) :
      L.flux ∈ T.peripheralBoundaries ↔ ∃ z ∈ singularChainsIn M T.truncationSurface 2,
        Finsupp.single (SingularSimplex.ofPath γ) 1 = singularChainBoundary M 2 z := by
    obtain ⟨hinj, a, b, hab⟩ := h
    let C : L.SimpleCurve := ⟨x, γ, a, b, hinj, fun i s =>
      (Path.extend_apply γ (time i s).2).symm.trans (hab i s)⟩
    have hb (c : singularChain M 1) : chainClass T.truncationSurface c = 0 ↔
        ∃ z ∈ singularChainsIn M T.truncationSurface 2, c = singularChainBoundary M 2 z := by
      rw [← map_zero (chainClass _), chainClass_eq_iff, sub_zero]
    rw [← hb, C.chainClass_path hT.1.1, hb]
    exact Checks.CuspTriangulation.mem_peripheralBoundaries_iff hT
      ⟨L.flux, L.flux_eq_loopFlux ▸ loopFlux_mem_peripheralCycles L⟩
  exact ⟨fun ⟨⟨x, γ, h⟩, hf⟩ => ⟨x, γ, h, fun h' => hf ((key h).2 h')⟩,
    fun ⟨x, γ, h, h'⟩ => ⟨⟨x, γ, h⟩, fun hf => h' ((key h).1 hf)⟩⟩

end TuraevViro.GluedTetrahedra.CuspLoop

end
