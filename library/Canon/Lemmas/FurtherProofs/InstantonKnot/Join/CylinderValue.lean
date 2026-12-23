/-
The values of the cylinder over a slice which is a part of a three-manifold.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.TimeSpread

/-!
# The cylinder over a slice

The cylinder over a part of a closed three-manifold is a bordism from a slice to itself, if its
ends are shifted outwards.  Its value is the pairing, up to a factor.

## Main result

* `FurtherProofs.InstantonKnot.Values.exists_value_eq_of_slice`: the value.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {L : Y → Matrix (Fin 2) (Fin 2) ℂ}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {b : ℝ}

/-- **The value of the cylinder over a slice** is the pairing. -/
theorem Values.exists_value_eq_of_slice (F : Values) (hT : T.IsOriented (realLine.prod o))
    {N : FloerSlice} {a : N.Space → Y} (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a)
    (ha' : N.marked.orientation.Preserves o a) (hi : Injective a)
    (hN : N.bundle.IsOfLine fun y => L (a y)) (hb : 0 ≤ b)
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} {c S}
    (hX : X.IsLined T (fun p => L p.2) (univ ×ˢ range a) (fun _ p => (p.1 - b, a p.2))
      (fun _ p => (p.1 + b, a p.2)) c S) :
    ∃ σ : ℂ, σ ≠ 0 ∧ ∀ x ξ, F.value X x ξ = σ * ξ () (x ()) := by
  obtain ⟨τ, hτs, hτt, hτ, hτ', hτd, h1, h2⟩ := exists_timeSpread hb
  obtain ⟨E, hE, hEs, hEp⟩ := exists_piece (i := .refl (ℝ × Y)) (s := 0) (S := univ)
    contMDiffOn_id contMDiffOn_id (fun q _ => Manifold.Orientation.preservesAt_id _ q) N.isOriented
    ha hi ha' hT isOpen_univ fun _ _ _ => mem_univ _
  have hZ := SliceIso.isCylinder_straight N
  obtain ⟨j, hjs, hjt, hj, hin, hout⟩ := hZ
  have hj' := hj.symm
  set A : OpenPartialHomeomorph (SliceIso.straight N).toBordism.Space (ℝ × Y) :=
    j.symm.trans ((τ.prod (.refl N.Space)).trans E)
  have hA (x) : A x = (τ (j.symm x).1, a (j.symm x).2) := (hE _).trans (Prod.ext (add_zero _) rfl)
  have hAs : A.source = univ := by
    refine eq_univ_of_forall fun x => ⟨?_, ⟨?_, mem_univ _⟩, ?_⟩
    · exact hjt ▸ mem_univ x
    · exact hτs ▸ mem_univ _
    · exact hEs ▸ mem_univ _
  have hL : (SliceIso.straight N).toBordism.IsLined T (fun p => L p.2) (univ ×ˢ range a)
      (fun _ p => (p.1 - b, a p.2)) (fun _ p => (p.1 + b, a p.2)) A
        fun x => N.turn (fun y => L (a y)) (j.symm x).2 := by
    refine ⟨hAs, ?_, ?_, ?_, fun _ p hp => ?_, fun _ p hp => ?_, fun _ p hp => ?_, fun _ p hp => ?_⟩
    · rw [← A.image_source_eq_target, hAs, image_univ]
      ext ⟨t, y⟩
      constructor
      · rintro ⟨x, hx⟩
        rw [hA] at hx
        exact ⟨mem_univ _, _, congrArg Prod.snd hx⟩
      · rintro ⟨-, y, rfl⟩
        refine ⟨j (τ.symm t, y), ?_⟩
        rw [hA, j.left_inv (hjs ▸ mem_univ _)]
        exact Prod.ext (τ.right_inv (hτt ▸ mem_univ _)) rfl
    · refine hj'.isPositive.trans ((MetricFrame.isPositive_prod (g := .refl N.Space)
        hτ.contDiffOn hτ'.contDiffOn contMDiffOn_id contMDiffOn_id fun t _ x _ =>
          ⟨1, by simpa using hτd t, fun i => ?_⟩).trans hEp)
      refine (congrArg (fun f => f (N.frame.frame i x)) (mfderiv_id (I := 𝓡 3) (x := x))).trans ?_
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rfl
    · have h3 := (FloerSlice.isLineBy_turn hN).cylinder.of_agreesAlong hjt hj'
      exact (funext fun x => congrArg L (congrArg Prod.snd (hA x)) :
        (fun x => L (A x).2) = fun x => L (a (j.symm x).2)) ▸ h3
    · rw [hA, hin p (by linarith), j.left_inv (hjs ▸ mem_univ _), h1 _ hp]
    · rw [hA, hout p (by linarith), j.left_inv (hjs ▸ mem_univ _), h2 _ hp]
    · rw [hin p (by linarith), j.left_inv (hjs ▸ mem_univ _)]
    · rw [hout p (by linarith), j.left_inv (hjs ▸ mem_univ _)]
  obtain ⟨r, hr, h3⟩ := F.value_isIsomorphism (hL.isIsomorphism hX)
  obtain ⟨r', hr', h4⟩ := F.value_cylinder (SliceIso.isCylinder_straight N)
  exact ⟨r * r', mul_ne_zero hr hr', fun x ξ => by rw [h3, h4, mul_assoc]⟩

end FurtherProofs.InstantonKnot
