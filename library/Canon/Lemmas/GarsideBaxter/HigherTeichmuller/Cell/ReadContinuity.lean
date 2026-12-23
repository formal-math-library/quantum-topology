/-
The coordinates read from a continuous family of positive representations are continuous.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Continuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ReadCoordinates

/-!
# Continuity of the coordinates that are read

The frame of three flags in general position is continuous in the flags.  So along a family of
positive representations, continuous at every element of the group and with continuous flags at
the endpoints, the coordinates of the polygon are continuous, and so is the twist where the two
monodromies are triangular with distinct diagonals and the gluing element is a positive crossing.

## Main statements

* `GarsideBaxter.HigherTeichmuller.continuousAt_projFrame`: the frame of a generic triple.
* `GarsideBaxter.HigherTeichmuller.continuous_readCoord`: the coordinates of the polygon.
* `GarsideBaxter.HigherTeichmuller.continuousAt_twistCoord`: the twist.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization Topology

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} {Z : Type*} [TopologicalSpace Z]

/-! ### The frame of three flags -/

/-- The determinant of a list of continuous rows is continuous. -/
theorem continuous_rowsDet (l : List (Z → Fin m → ℝ)) (hl : ∀ f ∈ l, Continuous f) :
    Continuous fun z => rowsDet (l.map fun f => f z) := by
  refine Continuous.matrix_det (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < l.length
  · refine (hl l[(i : ℕ)] (List.getElem_mem h)).congr fun z => ?_
    funext j
    simp [rowsMatrix, h]
  · refine (continuous_const (y := (0 : Fin m → ℝ))).congr fun z => ?_
    funext j
    simp [rowsMatrix, h]

/-- The frame matrix is continuous on generic frames. -/
theorem continuous_frameMatrix {g : Z → Fin 3 → Matrix (Fin m) (Fin m) ℝ}
    (hg : ∀ i, Continuous fun z => g z i) (hgen : ∀ z, IsGenericFrames (g z)) :
    Continuous fun z => frameMatrix (g z) := by
  have hcol : ∀ i k, Continuous fun z => colVec (g z i) k := fun i k => by
    unfold colVec
    split_ifs with h
    · exact continuous_pi fun j => (hg i).matrix_elem j _
    · exact continuous_const
  refine continuous_matrix fun i j => ?_
  have hmin : Continuous fun z => frameMinor (g z) i (m - 1 - i) (0 + 1) := by
    refine (continuous_rowsDet
      ((List.range i).map (fun k z => colVec (g z 0) k) ++
        ((List.range (m - 1 - i)).map (fun k z => colVec (g z 1) k) ++
          (List.range (0 + 1)).map fun k z => colVec (g z 2) k)) fun f hf => ?_).congr fun z => ?_
    · simp only [List.mem_append, List.mem_map] at hf
      obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ := hf <;> exact hcol _ k
    · simp [frameMinor, prefixCols, List.map_map, Function.comp_def]
  have hcov : Continuous fun z => frameCovector (g z) i (m - 1 - i) 0 j := by
    refine (continuous_rowsDet
      ((List.range i).map (fun k z => colVec (g z 0) k) ++
        ((List.range (m - 1 - i)).map (fun k z => colVec (g z 1) k) ++
          [fun _ => Pi.single j 1])) fun f hf => ?_).congr fun z => ?_
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
      obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ | rfl := hf
      exacts [hcol _ k, hcol _ k, continuous_const]
    · simp [frameCovector, prefixCols, List.map_map, Function.comp_def]
  simp only [frameMatrix, frameRow, of_apply, Pi.smul_apply, smul_eq_mul]
  exact (continuous_const.div hmin fun z => hgen z _ _ _ (by omega)).mul hcov

/-- **The frame of three flags is continuous** at a triple in general position. -/
theorem continuousAt_projFrame {G : Fin 3 → RealFlag m} (hG : IsGenericTriple G) (hm : 0 < m) :
    ContinuousAt (Y := RealPGL m) (fun F : Fin 3 → RealFlag m => projFrame F) G := by
  obtain ⟨g₀, rfl⟩ := (isOpenQuotientMap_flagTuple 3).surjective G
  refine (isOpenQuotientMap_flagTuple 3).continuousAt_comp_iff.1 ?_
  set s : Set (Fin 3 → GL (Fin m) ℝ) := {g | IsGenericTriple fun i => (g i : RealFlag m)}
  have hs : IsOpen s :=
    isOpen_setOf_isGenericTriple.preimage (isOpenQuotientMap_flagTuple 3).continuous
  refine ContinuousOn.continuousAt ?_ (hs.mem_nhds hG)
  rw [continuousOn_iff_continuous_domRestrict]
  have hgen : ∀ g : s, IsGenericFrames fun i => (g.1 i : Matrix (Fin m) (Fin m) ℝ) :=
    fun g => (isGenericFrames_iff g.1).2 g.2
  refine (continuous_matrixClass (continuous_frameMatrix (g := fun g : s => fun i =>
    (g.1 i : Matrix (Fin m) (Fin m) ℝ)) (fun i => Units.continuous_val.comp
      ((continuous_apply i).comp continuous_subtype_val)) hgen)
    fun g => det_frameMatrix_ne_zero (hgen g)).congr fun g => ?_
  exact ((projFrame_mk g.1 hm (hgen g)).trans (dif_pos _)).symm

/-- The eigenframe is continuous at a triangular monodromy with distinct diagonal. -/
theorem continuousAt_eigenFrame {P X : Z → RealPGL m} {z : Z} (hP : ContinuousAt P z)
    (hX : ContinuousAt X z)
    (h : ∃ d, IsTriangularClass (P z * X z * (P z)⁻¹) d ∧ Function.Injective d) :
    ContinuousAt (Y := RealPGL m) (fun y => eigenFrame (P y) (X y)) z := by
  obtain ⟨d, hd, hd'⟩ := h
  have h2 : ContinuousAt (Y := RealPGL m) (fun y => eigenClass (P y * X y * (P y)⁻¹)) z :=
    ContinuousAt.comp (x := z) (g := fun A : RealPGL m => show RealPGL m from eigenClass A)
      (f := fun y => P y * X y * (P y)⁻¹) (continuousAt_eigenClass hd hd')
      ((hP.mul hX).mul hP.inv)
  exact h2.inv.mul hP

/-! ### Reading a family of representations -/

variable {M : PolygonModel r} {f : Z → CellGroup r →* RealPGL m}
  {Ψ : Z → ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- **The coordinates of the polygon of a family are continuous.** -/
theorem continuous_readCoord (hΨ : ∀ z, IsPositiveMapOf M.hol (f z) (Ψ z))
    (hf : ∀ γ, Continuous fun z => f z γ)
    (hΨc : ∀ x ∈ geodesicEndpoints M.hol, Continuous fun z => Ψ z x) :
    Continuous fun z => readCoord (Ψ z ∘ M.vertex) (pglHom (f z)) :=
  continuous_iff_continuousAt.2 fun z =>
    continuousAt_polygonCoord (G := fun y => Ψ y ∘ M.vertex) (h := fun y j => f y (sidePairing j))
      (fun j => (hΨc _ (M.vertex_mem j)).continuousAt) (fun _ => (hf _).continuousAt)
      (hΨ z).isPositiveTuple_vertices (hΨ z).isPositiveTuple_sideQuad

/-- **The twist of a family is continuous** where the two monodromies are triangular with distinct
diagonals in their frames and the gluing element is a crossing with positive values. -/
theorem continuousAt_twistCoord (hm : 0 < m) (hf : ∀ γ, Continuous fun z => f z γ)
    (hΨc : ∀ x ∈ geodesicEndpoints M.hol, Continuous fun z => Ψ z x) {z : Z}
    (h0 : IsGenericTriple ![Ψ z (M.vertex 0), Ψ z (M.vertex 1), Ψ z (M.vertex 2)])
    (hN : IsGenericTriple
      ![Ψ z (M.vertex (halfTurn r)), Ψ z (M.vertex (halfTurn r + 1)), Ψ z (M.vertex 0)])
    (hstart : ∃ d, IsTriangularClass
      (projFrame ![Ψ z (M.vertex 0), Ψ z (M.vertex 1), Ψ z (M.vertex 2)] *
        (pglHom (f z) (startLoop r))⁻¹ *
        (projFrame ![Ψ z (M.vertex 0), Ψ z (M.vertex 1), Ψ z (M.vertex 2)])⁻¹) d ∧
      Function.Injective d)
    (hhalf : ∃ d, IsTriangularClass
      (projFrame ![Ψ z (M.vertex (halfTurn r)), Ψ z (M.vertex (halfTurn r + 1)), Ψ z (M.vertex 0)] *
        (pglHom (f z) (halfLoop r))⁻¹ *
        (projFrame
          ![Ψ z (M.vertex (halfTurn r)), Ψ z (M.vertex (halfTurn r + 1)), Ψ z (M.vertex 0)])⁻¹) d ∧
      Function.Injective d)
    (hcross : ∃ s : ℕ → ℝ, (∀ a, 0 < a → a < m → 0 < s a) ∧
      twistElement (Ψ z ∘ M.vertex) (pglHom (f z)) = crossClass s) :
    ContinuousAt (fun y => twistCoord (Ψ y ∘ M.vertex) (pglHom (f y))) z := by
  obtain ⟨s, hs, he⟩ := hcross
  have hframe : ∀ a b c : Fin (4 * r + 6),
      IsGenericTriple ![Ψ z (M.vertex a), Ψ z (M.vertex b), Ψ z (M.vertex c)] →
        ContinuousAt (Y := RealPGL m)
          (fun y => projFrame ![Ψ y (M.vertex a), Ψ y (M.vertex b), Ψ y (M.vertex c)]) z := by
    intro a b c hgen
    refine ContinuousAt.comp' (g := fun F : Fin 3 → RealFlag m => show RealPGL m from projFrame F)
      (f := fun y => ![Ψ y (M.vertex a), Ψ y (M.vertex b), Ψ y (M.vertex c)])
      (continuousAt_projFrame hgen hm) (continuousAt_pi.2 fun i => ?_)
    fin_cases i <;> exact (hΨc _ (M.vertex_mem _)).continuousAt
  have hT : ContinuousAt (Y := RealPGL m)
      (fun y => twistElement (Ψ y ∘ M.vertex) (pglHom (f y))) z :=
    ((continuousAt_eigenFrame (hframe _ _ _ hN) (hf _).continuousAt.inv hhalf).mul
      (hf _).continuousAt).mul
      (continuousAt_eigenFrame (hframe _ _ _ h0) (hf _).continuousAt.inv hstart).inv
  refine continuousAt_pi.2 fun k => ?_
  have hk : (k : ℕ) + 1 < m := by have := k.isLt; exact Nat.add_lt_of_lt_sub this
  have ha : ContinuousAt (fun y => antiRatio (twistElement (Ψ y ∘ M.vertex) (pglHom (f y)))
      ((k : ℕ) + 1)) z := by
    refine ContinuousAt.comp' (g := fun A : RealPGL m => antiRatio A ((k : ℕ) + 1))
      (f := fun y => show RealPGL m from twistElement (Ψ y ∘ M.vertex) (pglHom (f y))) ?_ hT
    rw [he]
    exact continuousAt_antiRatio (fun a ha ham => (hs a ha ham).ne') k.val.succ_pos hk
  refine ha.log ?_
  rw [he, antiRatio_crossClass (fun a ha ham => (hs a ha ham).ne') k.val.succ_pos hk]
  exact (hs _ k.val.succ_pos hk).ne'

end GarsideBaxter.HigherTeichmuller
