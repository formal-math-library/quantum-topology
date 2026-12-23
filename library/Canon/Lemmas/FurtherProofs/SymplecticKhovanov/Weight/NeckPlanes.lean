/-
Structures with necks for which the coordinates of the planes stay holomorphic.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Drift
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure

/-!
# The planes over the necks

The coordinates of the planes are holomorphic where a family of structures is that of a product.  A
flow that does not move these coordinates carries such a family to another one, and one such family
may be inserted in the other.  So the structures on a neck keep the planes holomorphic there, if its
flow does not move them.

## Main results

* `SymplecticKhovanov.CoversPlanes.carriedFamily`, `SymplecticKhovanov.CoversPlanes.insertFamily`:
  carried and inserted families.
* `SymplecticKhovanov.coversPlanes_fibres`: the structures on a neck.
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer SeidelSmith Set
open FloerAnalysis.GLUB (flatPath)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P] {S : Set ℂ}

/-- A family that is carried along by a flow which does not move the coordinates of the planes in
`S`. -/
theorem CoversPlanes.carriedFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : P × (Fin N → ℂ) → E} {F : ℝ → P × (Fin N → ℂ) → P × (Fin N → ℂ)}
    (hF : IsSymplecticFlow (d := d + N) ι F) (hS : IsOpen S)
    (hFS : ∀ t p k, p.2 k ∈ S → (F t p).2 k = p.2 k) {c : (ℝ × ℝ) × (P × (Fin N → ℂ)) → ℝ}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (P × (Fin N → ℂ))} {r : ℝ}
    (hK : CoversPlanes S (K r)) : CoversPlanes S (carriedFamily F c K r) := by
  have h1 (t : ℝ) (p : P × (Fin N → ℂ)) {k : Fin N} (hk : p.2 k ∈ S) (v : Fin (d + N) → ℂ) :
      ((joinEquiv d N).symm (flowDeriv F t p v)).2 k = ((joinEquiv d N).symm v).2 k := by
    have h2 : (fun p => (F t p).2 k) =ᶠ[𝓝 p] fun p => p.2 k := by
      filter_upwards [(hS.preimage ((continuous_apply k).comp continuous_snd)).mem_nhds hk]
        with q hq using hFS t q k hq
    have h3 := mfderiv_comp p
      ((contMDiff_plane (d := d) k).mdifferentiableAt (x := F t p) (by simp))
      ((hF.contMDiff_apply t).mdifferentiableAt (x := p) (by simp))
    refine (derivAt_plane (F t p) k _).symm.trans (Eq.trans ?_ (derivAt_plane p k v))
    exact (congrArg (fun L : (Fin (d + N) → ℂ) →L[ℝ] ℂ => L v) (h3.symm.trans h2.mfderiv_eq))
  intro s hs p k hk v
  refine (h1 _ _ ?_ _).trans ((hK s hs _ k ?_ _).trans (congrArg (Complex.I * ·) (h1 _ _ hk v)))
  · rwa [hFS _ _ _ hk]
  · rwa [hFS _ _ _ hk]

/-- Two families, one inserted in the other. -/
theorem CoversPlanes.insertFamily {J K : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ)
    (P × (Fin N → ℂ))} {r : ℝ} (hJ : CoversPlanes S (J r)) (hK : CoversPlanes S (K r)) :
    CoversPlanes S (insertFamily J K r) := by
  intro s hs p k hk v
  have h1 : ∀ a b c : Fin (d + N) → ℂ, ((joinEquiv d N).symm (a + b - c)).2 k =
      ((joinEquiv d N).symm a).2 k + ((joinEquiv d N).symm b).2 k -
        ((joinEquiv d N).symm c).2 k := fun a b c => by simp
  refine (h1 _ _ _).trans ?_
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hJ s hs p k hk v) (hK s hs p k hk v))
    (congrFun (congrArg Prod.snd (joinEquiv_symm_smul Complex.I v)) k)).trans ?_
  exact add_sub_cancel_right _ _

/-- The parameter of the structures over a half annulus. -/
theorem half_add_neckAngle_mem {a r s t : ℝ} {b : Bool} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 + bendFunction (fun β => neckAngle a r (edgeCoordinate b β)) (t, s) ∈ Icc (0 : ℝ) 1 := by
  have h1 : |bendFunction (fun β => neckAngle a r (edgeCoordinate b β)) (t, s)| ≤ 1 / 2 := by
    rw [bendFunction]
    split_ifs
    · exact abs_neckAngle_le (re_edgeCoordinate_nonneg (by simpa using hs))
    · norm_num
  rw [abs_le] at h1
  constructor <;> linarith

/-- The structures over a half annulus. -/
theorem coversPlanes_fibres {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : P × (Fin N → ℂ) → E} {D : NeckData (d + N) (P × (Fin N → ℂ))}
    (hF : IsSymplecticFlow (d := d + N) ι D.flow) (hS : IsOpen S)
    (hFS : ∀ t p k, p.2 k ∈ S → (D.flow t p).2 k = p.2 k) (hD : ∀ r, CoversPlanes S (D.family r))
    (a r : ℝ) (b : Bool) (t : ℝ) : CoversPlanes S (D.fibres a r b t) :=
  CoversPlanes.carriedFamily hF hS hFS fun _ hs p k hk v =>
    hD _ _ (half_add_neckAngle_mem hs) p k hk v

end SymplecticKhovanov
