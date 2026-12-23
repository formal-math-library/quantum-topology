import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Manifold3.OrientedSurgery

/-!
# Tubes of a link with one more component

The last component of a link and its solid torus are put beside thinner solid tori of the other
components, and are carried along by a map that is defined off the other components.

## Main results

* `FurtherProofs.InstantonKnot.exists_tube_snoc`: thinner solid tori of the other components.
* `FurtherProofs.InstantonKnot.exists_imageTube_last`: the image of the last solid torus.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {LS : Link (𝓡 3) M (n + 1)}

/-- **Tubes of a link with one more component.**  In a tube of the larger link the solid tori of
the other components may be replaced by solid tori inside them. -/
theorem exists_tube_snoc (T₀ : Tube L) (TS : Tube LS) (hLS : ∀ j t, LS j.castSucc t = L j t)
    (hsub : ∀ j, range (T₀ j) ⊆ range (TS j.castSucc)) :
    ∃ T : Tube LS, (∀ j p, T j.castSucc p = T₀ j p) ∧
      ∀ p, T (Fin.last n) p = TS (Fin.last n) p := by
  let F : Fin (n + 1) → ℝ × ℂ → M := Fin.lastCases (TS (Fin.last n)) fun j => T₀ j
  have hlast : F (Fin.last n) = TS (Fin.last n) := Fin.lastCases_last
  have hcast : ∀ j : Fin n, F j.castSucc = T₀ j := fun j => Fin.lastCases_castSucc j
  have hne : ∀ j p q, T₀ j p ≠ TS (Fin.last n) q := fun j p q e => by
    obtain ⟨p', hp'⟩ := hsub j (mem_range_self p)
    exact (Fin.castSucc_lt_last j).ne (TS.injective (hp'.trans e)).1
  refine ⟨{
    toFun := F
    contMDiff' := fun i => ?_
    periodic' := fun i => ?_
    mfderiv_injective' := fun i => ?_
    injective' := fun i j s t w w' e => ?_
    core' := fun i t => ?_ }, fun j p => congrFun (hcast j) p, fun p => congrFun hlast p⟩
  · cases i using Fin.lastCases with
    | last => exact hlast ▸ TS.contMDiff _
    | cast j => exact hcast j ▸ T₀.contMDiff j
  · cases i using Fin.lastCases with
    | last => exact hlast ▸ TS.periodic _
    | cast j => exact hcast j ▸ T₀.periodic j
  · cases i using Fin.lastCases with
    | last => exact hlast ▸ TS.mfderiv_injective _
    | cast j => exact hcast j ▸ T₀.mfderiv_injective j
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        rw [hlast] at e
        exact TS.injective e
      | cast j =>
        rw [hlast, hcast] at e
        exact absurd e.symm (hne j _ _)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [hlast, hcast] at e
        exact absurd e (hne i _ _)
      | cast j =>
        rw [hcast, hcast] at e
        obtain ⟨hij, h⟩ := T₀.injective e
        exact ⟨congrArg Fin.castSucc hij, h⟩
  · cases i using Fin.lastCases with
    | last => exact (congrFun hlast _).trans (TS.core _ t)
    | cast j => exact (congrFun (hcast j) _).trans ((T₀.core j t).trans (hLS j t).symm)

variable [IsManifold (𝓡 3) ∞ M] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The last solid torus is carried along** by a map which off the other components is an
injective, orientation preserving local diffeomorphism. -/
theorem exists_imageTube_last (T : Tube LS) (hLS : ∀ j t, LS j.castSucc t = L j t)
    {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y}
    (hT : T.PreservesOrientation o) {g : M → Y} (hinj : InjOn g L.carrierᶜ)
    (hloc : ∀ x ∉ L.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hor : ∀ x ∉ L.carrier, o.PreservesAt oY g x) :
    ∃ (K : Link (𝓡 3) Y 1) (TK : Tube K), TK.PreservesOrientation oY ∧
      ∀ p, TK 0 p = g (T (Fin.last n) p) := by
  have hoff : ∀ p, T (Fin.last n) p ∉ L.carrier := fun p hp => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hp
    rw [← hLS, ← T.core] at e
    exact (Fin.castSucc_lt_last j).ne (T.injective e).1
  have hcore : ∀ t, LS (Fin.last n) t ∉ L.carrier := fun t => T.core (Fin.last n) t ▸ hoff _
  let K : Link (𝓡 3) Y 1 :=
    { isManifold := inferInstance
      t2Space := inferInstance
      toFun := fun _ t => g (LS (Fin.last n) t)
      contMDiff' := fun _ t => (hloc _ (hcore t)).contMDiffAt.comp t (LS.contMDiff _ t)
      periodic' := fun _ t => congrArg g (LS.periodic _ t)
      mfderiv_ne_zero' := fun _ t e => by
        have hd := hloc _ (hcore t)
        rw [show (fun s => g (LS (Fin.last n) s)) = g ∘ LS (Fin.last n) from rfl,
          mfderiv_comp t (hd.mdifferentiableAt (by simp))
            ((LS.contMDiff _ t).mdifferentiableAt (by simp))] at e
        refine LS.mfderiv_ne_zero _ t (ContinuousLinearMap.ext fun v =>
          (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
        exact (DFunLike.congr_fun e v).trans
          (map_zero (mfderiv (𝓡 3) (𝓡 3) g (LS (Fin.last n) t))).symm
      injective' := fun i j s t e =>
        ⟨Subsingleton.elim i j, (LS.injective (hinj (hcore s) (hcore t) e)).2⟩ }
  let TK : Tube K :=
    { toFun := fun _ p => g (T (Fin.last n) p)
      contMDiff' := fun _ p => (hloc _ (hoff p)).contMDiffAt.comp p (T.contMDiff _ p)
      periodic' := fun _ t w => congrArg g (T.periodic _ t w)
      mfderiv_injective' := fun _ p => by
        have hd := hloc _ (hoff p)
        rw [show (fun x => g (T (Fin.last n) x)) = g ∘ T (Fin.last n) from rfl,
          mfderiv_comp p (hd.mdifferentiableAt (by simp))
            ((T.contMDiff _ p).mdifferentiableAt (by simp))]
        exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (T.mfderiv_injective _ p)
      injective' := fun i j s t w w' e =>
        ⟨Subsingleton.elim i j, (T.injective (hinj (hoff _) (hoff _) e)).2⟩
      core' := fun _ t => congrArg g (T.core _ t) }
  exact ⟨K, TK, fun _ x => Manifold.Orientation.PreservesAt.comp (f := T (Fin.last n)) (g := g)
    (hor _ (hoff x)) (hT _ x) ((hloc _ (hoff x)).mdifferentiableAt (by simp))
    ((T.contMDiff_self _ x).mdifferentiableAt (by simp)), fun _ => rfl⟩

end FurtherProofs.InstantonKnot

end
