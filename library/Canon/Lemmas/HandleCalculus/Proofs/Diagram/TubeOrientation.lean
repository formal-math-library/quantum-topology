/-
The orientation of the core of an oriented tube with fibre the plane.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Orientations of cores of tubes

The core of a tube `S × ℝⁿ → X` in an oriented manifold has an orientation for which the tube,
oriented by the core followed by the fibre, preserves orientation, when the product of the two
dimensions is even.

## Main results

* `HandleCalculus.exists_orientation_preserves_prod`: the orientation of the core.
-/

open Set Module Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S] [LocallyConnectedSpace S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The core of a tube has an orientation which, followed by that of the fibre, the tube
preserves. -/
theorem exists_orientation_preserves_prod (o : Manifold.Orientation I X)
    {Φ : S × EuclideanSpace ℝ (Fin n) → X}
    (hΦ : IsLocalDiffeomorph (J.prod (𝓡 n)) I ∞ Φ) (heven : Even (finrank ℝ F * n)) :
    ∃ R : Manifold.Orientation J S,
      (R.prod (Manifold.Orientation.euclidean n)).Preserves o Φ := by
  have hs : ContMDiff ((𝓡 n).prod J) (J.prod (𝓡 n)) ∞
      (Prod.swap : EuclideanSpace ℝ (Fin n) × S → S × EuclideanSpace ℝ (Fin n)) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hd : MDifferentiable ((𝓡 n).prod J) (J.prod (𝓡 n))
      (Prod.swap : EuclideanSpace ℝ (Fin n) × S → S × EuclideanSpace ℝ (Fin n)) :=
    hs.mdifferentiable (by simp)
  have hT : ContMDiff ((𝓡 n).prod J) I 1 (Φ ∘ Prod.swap) :=
    (hΦ.contMDiff.comp hs).of_le (by simp)
  have hb : ∀ q, Bijective (mfderiv ((𝓡 n).prod J) I (Φ ∘ Prod.swap) q) := fun q => by
    rw [mfderiv_comp q ((hΦ _).mdifferentiableAt (by simp)) (hd q)]
    refine ((hΦ _).bijective_mfderiv (by simp)).comp ?_
    have hw : ∀ v, mfderiv ((𝓡 n).prod J) (J.prod (𝓡 n)) Prod.swap q v = (v.2, v.1) :=
      fun v => mfderiv_prod_swap q v
    refine ⟨fun v v' h => ?_, fun v => ⟨(v.2, v.1), hw _⟩⟩
    have h' := (hw v).symm.trans (h.trans (hw v'))
    exact Prod.ext (congrArg Prod.snd h' :) (congrArg Prod.fst h' :)
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_eq_prod_right (Manifold.Orientation.euclidean n)
    (0 : EuclideanSpace ℝ (Fin n)) (o.comap _ hT hb)
  refine ⟨R, Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun q => ?_⟩
  have h0 : ((Manifold.Orientation.euclidean n).prod R).PreservesAt o (Φ ∘ Prod.swap)
      (0, q.1) := by
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap o _ hT hb (0, q.1)
    refine ⟨A, hA, ?_⟩
    rw [← hR q.1]
    exact hAo
  have hq : ((Manifold.Orientation.euclidean n).prod R).PreservesAt o (Φ ∘ Prod.swap)
      (q.2, q.1) :=
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      (U := univ ×ˢ connectedComponent q.1) (isOpen_univ.prod isOpen_connectedComponent)
      (isPreconnected_univ.prod isPreconnected_connectedComponent)
      (fun p _ => hT.contMDiffAt.contMDiffWithinAt) (fun p _ => hb p)
      ⟨mem_univ _, mem_connectedComponent⟩ h0 ⟨mem_univ _, mem_connectedComponent⟩
  have hsw : ((Manifold.Orientation.euclidean n).prod R).Preserves
      (R.prod (Manifold.Orientation.euclidean n)) Prod.swap :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _
      (by rw [finrank_euclideanSpace_fin, Nat.mul_comm]; exact heven)
  exact Manifold.Orientation.PreservesAt.of_comp_right (hsw (q.2, q.1)) hq
    ((hΦ _).mdifferentiableAt (by simp)) (hd _)

end HandleCalculus
