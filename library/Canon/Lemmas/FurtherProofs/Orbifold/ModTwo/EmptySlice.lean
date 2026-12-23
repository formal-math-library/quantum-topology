/-
Slices over which no connection is flat.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleSlice
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.MiddleSlice
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Embedded

/-!
# Slices without flat connections

Let no connection on the bundle of a slice be flat.  Then the slice without its perturbation has no
generators.  It lies in the middle of the cylinder over the slice.  So the complex modulo two of the
slice is contractible, and symmetries keep the homotopy.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_contraction`
-/

open scoped Manifold Quaternion
open Matrix Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open Bordism SliceType
open FurtherProofs.InstantonKnot (formMap)

/-- The slice without its perturbation. -/
private def unperturbed (N : SliceDatum (𝓡 3)) : SliceDatum (𝓡 3) :=
  { N with term := (0 : SliceTerm N.bundle) }

/-- Critical connections without a perturbation are flat. -/
private theorem curvature_eq_zero {N : SliceDatum (𝓡 3)}
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : (0 : SliceTerm N.bundle).IsCritical B) (i j : Fin 3) (x : N.Slice) :
    N.bundle.curvature B i j x = 0 := by
  have h0 (k : Fin 3) : N.bundle.curvature B (k + 1) (k + 2) x = 0 :=
    (add_zero _).symm.trans (h.2 k x)
  have h1 : ∀ i j : Fin 3,
      i = j ∨ (∃ k, i = k + 1 ∧ j = k + 2) ∨ ∃ k, i = k + 2 ∧ j = k + 1 := by decide
  obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := h1 i j
  · linear_combination (norm := module) (1 / 2 : ℝ) • N.bundle.curvature_swap B i i x
  · exact h0 k
  · rw [QuaternionBundle.curvature_swap, h0, neg_zero]

variable {N : ModTwoSlice}

private theorem isRegularModTwo (h0 : ∀ B, ¬(0 : SliceTerm N.datum.bundle).IsCritical B) :
    (unperturbed N.datum).IsRegularModTwo :=
  have : IsEmpty (unperturbed N.datum).CriticalClass := ⟨fun s => h0 _ s.out.2⟩
  { connectedSpace := N.connectedSpace
    isSmoothTerm := show (0 : SliceTerm N.datum.bundle).IsSmoothTerm from
      SliceTerm.isSmoothTerm_ofField .zero
    isRegular := fun B hB => (h0 B hB).elim
    isRegularTo := fun x => isEmptyElim (α := (unperturbed N.datum).CriticalClass) (x (.inl 0))
    exists_detects := N.exists_isSmoothTerm_detects
    exists_isClock := isEmptyElim }

variable {Γ : Type}

/-- The symmetries of the slice keep the equation without perturbation. -/
private def symmetries (h0 : ∀ B, ¬(0 : SliceTerm N.datum.bundle).IsCritical B)
    (u : N.datum.Symmetries Γ) : (unperturbed N.datum).Symmetries Γ where
  turn := u.turn
  shift := u.shift
  isTurn := u.isTurn
  isFreeSymmetry _ := ⟨fun _ _ _ => (map_zero (formMap 1 _)).symm, fun hB => (h0 _ hB).elim⟩

/-- **Slices without flat connections** have contractible complexes modulo two. -/
theorem exists_contraction (h : ∀ B, N.datum.bundle.IsConnection B →
      ∃ i j x, N.datum.bundle.curvature B i j x ≠ 0) {u : N.datum.Symmetries Γ} (hu : u.Detects) :
    ∃ n : Matrix N.Generator N.Generator (ZMod 2),
      (∀ g s t, n (u.perm g s) (u.perm g t) = n s t) ∧
        N.differential * n + n * N.differential = 1 := by
  have h0 B (hB : (0 : SliceTerm N.datum.bundle).IsCritical B) : False := by
    obtain ⟨i, j, x, hx⟩ := h B hB.1
    exact hx (curvature_eq_zero hB i j x)
  let K : ModTwoSlice := (isRegularModTwo h0).slice
  let k : K.datum.Symmetries Γ := symmetries h0 u
  have hK : IsEmpty K.Generator := ⟨fun s => h0 _ s.out.2⟩
  have : ConnectedSpace (datum N).Slice := N.connectedSpace
  obtain ⟨X, L, R, a, a₁, a₂, b, b', hX, hXF, hL, hR⟩ :=
    SliceType.exists_isEmbedded_middle (N := N) (K := K) N.datum.hasIndexStep
      (φ := .refl N.datum.Slice) rfl rfl (.refl _)
  have hU (g : Γ) := (u.isTurn g).cylinder.isBundleMap
  have hX' := hXF.isSymmetry (U := fun g p => u.turn g p.2)
    (u := Sum.rec (Sum.rec (fun _ => u) isEmptyElim) (Sum.rec isEmptyElim fun _ => u))
    (fun g => ⟨_, hU g⟩) (Sum.rec (fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩) (·.elim))
    (Sum.rec (·.elim) fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩)
  have hL' := hL.isSymmetry (U := fun g p => u.turn g p.2)
    (u := Sum.rec (Sum.rec (fun _ => u) isEmptyElim) (Sum.rec isEmptyElim fun _ => k))
    (fun g => ⟨_, hU g⟩) (Sum.rec (fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩) (·.elim))
    (Sum.rec (·.elim) fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩)
  have hR' := hR.isSymmetry (U := fun g p => u.turn g p.2)
    (u := Sum.rec (Sum.rec isEmptyElim fun _ => k) (Sum.rec (fun _ => u) isEmptyElim))
    (fun g => ⟨_, hU g⟩) (Sum.rec (·.elim) fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩)
    (Sum.rec (fun _ => ⟨0, le_rfl, fun _ _ _ => rfl⟩) (·.elim))
  have h1 (p : ℝ × N.datum.Slice) : a (a.symm p) = p := a.right_inv (hXF.target_eq.ge trivial)
  -- the numbers of solutions on the cylinder
  have hj : (X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm :
      Bordism (fun _ : Unit => N) fun _ : Unit => N).IsIsomorphism (line N N.datum.hasIndexStep) a
        fun _ => .refl ℝ ℍ[ℝ] :=
    ⟨hXF.source_eq, hXF.target_eq, hXF.agreesAlong.isPositive, fun _ _ _ => rfl,
      hXF.agreesAlong.isCovered,
      fun _ => ⟨0, fun p hp => ⟨hXF.incoming (.inl ()) p (hp.trans_eq neg_zero), rfl⟩⟩,
      fun _ => ⟨0, fun p hp => ⟨hXF.outgoing (.inr ()) p hp, rfl⟩⟩⟩
  have hX'' : (X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm :
      Bordism (fun _ : Unit => N) fun _ : Unit => N).IsSymmetry (fun g x => u.turn g (a x).2)
        (lineSymmetries u) :=
    ⟨hX'.exists_isBundleMap, fun _ => hX'.exists_incoming (.inl ()),
      fun _ => hX'.exists_outgoing (.inr ())⟩
  have hu' (e : Unit ⊕ Unit) : (lineSymmetries u e).Detects := by rcases e with e | e <;> exact hu
  obtain ⟨c, hc, -⟩ := hX''.exists_isKeptCount hu'
  obtain ⟨c₀, f, hc₀, hf, hcf⟩ := exists_isKeptCount_line hu
  obtain ⟨(f' : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N)), hf', hcf'⟩ :=
    hj.exists_boundary_eq hX'' (isSymmetry_line u) (fun _ _ _ => rfl) hu' hc hc₀
  obtain ⟨m, m', n, -, -, hn, h2⟩ := hX.exists_homotopy (U := fun g x => u.turn g (a x).2) (u := u)
    (k := k) hX' (by simpa [h1] using hL') (by simpa [h1] using hR') hu hu hc (f := f' + f)
    (fun g x => congrArg₂ (· + ·) (hf' g x) (hf g x)) (by
      have h1 (p q r : ZMod 2) : p + r = p + q + (q + r) := by
        revert p q r
        decide
      rw [map_add]
      exact funext fun x => (h1 _ _ _).trans (congrArg₂ (· + ·) (congrFun hcf' x) (congrFun hcf x)))
  refine ⟨n, hn, h2.symm.trans ?_⟩
  rw [show m * m' = 0 from Matrix.ext fun s t => Finset.sum_of_isEmpty _, zero_add]

end FurtherProofs.Orbifold.ModTwoSlice
