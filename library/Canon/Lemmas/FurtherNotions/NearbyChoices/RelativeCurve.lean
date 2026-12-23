/-
A smooth curve through marked surfaces whose complex structures converge to that of another one.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FurtherNotions.NearbyChoices.Convergence
import Canon.Lemmas.FurtherNotions.NearbyChoices.SurfaceCurve

/-!
# Marked surfaces relative to a marked surface

The marked surfaces of `S` are those of any marked surface `Y` of `S`.  Hence marked surfaces whose
complex structures converge to that of `Y` have a subsequence on a smooth curve from `Y`.

## Main definitions

* `FurtherNotions.composed`, `FurtherNotions.relative`: marked surfaces of `Y` as those of `S` and back.

## Main result

* `FurtherNotions.exists_curve_of_tendsto`: the curve.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.PathSpace FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherNotions

/-- Fields of endomorphisms converge when the constant paths do. -/
theorem tendsto_field_iff {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {ι : Type*} {l : Filter ι}
    {j : ι → EndomorphismField 𝓘(ℝ, E) X} {j₀ : EndomorphismField 𝓘(ℝ, E) X} :
    Tendsto j l (𝓝 j₀) ↔
      @Tendsto ι (EndomorphismPath 𝓘(ℝ, E) X) (fun i _ => j i) l (𝓝 fun _ => j₀) :=
  (⟨rfl⟩ : @Topology.IsInducing (EndomorphismField 𝓘(ℝ, E) X) (EndomorphismPath 𝓘(ℝ, E) X) _ _
    fun J _ => J).tendsto_nhds_iff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The marked surface `c` of the marked surface `Y` of `S`, as one of `S`. -/
def composed (Y : MarkedSurface S) (c : MarkedSurface Y.Carrier) : MarkedSurface S where
  Carrier := c.Carrier
  map := Y.map.trans c.map
  isOrientationPreservingOn p _ := by
    have h := det_mfderiv_comp (g := c.map) (f := Y.map) (x := p)
      (c.map.mdifferentiable (by simp) _) (Y.map.mdifferentiable (by simp) _)
    exact (mul_pos (c.isOrientationPreservingOn _ (mem_univ _))
      (Y.isOrientationPreservingOn p (mem_univ p))).trans_eq h.symm

/-- The marked surface `X` of `S` as one of the marked surface `Y`. -/
def relative (Y X : MarkedSurface S) : MarkedSurface Y.Carrier where
  Carrier := X.Carrier
  map := Y.map.symm.trans X.map
  isOrientationPreservingOn p _ := by
    have h := det_mfderiv_comp (g := X.map) (f := Y.map.symm) (x := p)
      (X.map.mdifferentiable (by simp) _) (Y.map.symm.mdifferentiable (by simp) _)
    exact (mul_pos (X.isOrientationPreservingOn _ (mem_univ _)) (BP.det_mfderiv_symm_pos Y.map
      (fun x => Y.isOrientationPreservingOn x (mem_univ x)) p)).trans_eq h.symm

omit [RiemannSurface S] in
/-- The marked surface itself. -/
theorem composed_refl (Y : MarkedSurface S) : composed Y (.refl Y.Carrier) = Y := rfl

omit [RiemannSurface S] in
/-- A marked surface is determined by the diffeomorphism onto the Riemann surface. -/
theorem eq_of_map_eq (X : MarkedSurface S) {m : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X.Carrier}
    (hm : IsOrientationPreservingOn m univ) (h : ∀ x, m x = X.map x) :
    (⟨X.Carrier, m, hm⟩ : MarkedSurface S) = X := by
  obtain rfl : m = X.map := Diffeomorph.ext h
  rfl

/-- A marked surface of `S`, read on another one and back. -/
theorem composed_relative (Y X : MarkedSurface S) : composed Y (relative Y X) = X :=
  eq_of_map_eq X _ fun x => congrArg X.map (Y.map.symm_apply_apply x)

/-- A marked surface relative to itself. -/
theorem relative_self (Y : MarkedSurface S) : relative Y Y = .refl Y.Carrier :=
  eq_of_map_eq (.refl Y.Carrier) _ fun x => Y.map.apply_symm_apply x

omit [RiemannSurface S] in
/-- A marked surface has one complex structure, read on `S`. -/
theorem exists_isStructure (X : MarkedSurface S) : ∃ j, IsStructure X j := by
  let A (x : S) : ℂ ≃L[ℝ] ℂ := X.map.mfderivToContinuousLinearEquiv (by simp) x
  exact ⟨fun x => (A x).symm.toContinuousLinearMap ∘L (Complex.I • ContinuousLinearMap.id ℝ ℂ) ∘L
    (A x).toContinuousLinearMap, fun x v => (A x).apply_symm_apply _⟩

/-- The identity of the surface carries complex structures read on `S` to those read on a marked
surface. -/
theorem IsStructure.relative {Y X : MarkedSurface S} {j : EndomorphismField 𝓘(ℝ, ℂ) S}
    {j' : EndomorphismField 𝓘(ℝ, ℂ) Y.Carrier} (h : IsStructure X j)
    (h' : IsStructure (relative Y X) j') (x : S) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x (j x v)) =
      j' (Y.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v) := by
  have hc : ∀ w : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (FurtherNotions.relative Y X).map (Y.map x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x w)) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w := fun w => by
    have h1 := mfderiv_comp x ((FurtherNotions.relative Y X).map.mdifferentiable (by simp) (Y.map x))
      (Y.map.mdifferentiable (by simp) x)
    rw [show ⇑(FurtherNotions.relative Y X).map ∘ ⇑Y.map = X.map from
      funext fun x => congrArg X.map (Y.map.symm_apply_apply x)] at h1
    exact (DFunLike.congr_fun h1 w).symm
  refine ((FurtherNotions.relative Y X).map.mfderivToContinuousLinearEquiv (by simp)
    (Y.map x)).injective ?_
  exact (hc _).trans ((h x v).trans ((congrArg (Complex.I * ·) (hc v).symm).trans (h' _ _).symm))

variable [CompactSpace S] {X : ℕ → MarkedSurface S} {Y : MarkedSurface S}
  {j : ℕ → EndomorphismField 𝓘(ℝ, ℂ) S} {j₀ : EndomorphismField 𝓘(ℝ, ℂ) S}

/-- **The special curve of marked surfaces.**  Marked surfaces whose complex structures converge to
that of a marked surface have a subsequence on a smooth curve of marked surfaces. -/
theorem exists_curve_of_tendsto (hj : ∀ n, IsStructure (X n) (j n)) (hj₀ : IsStructure Y j₀)
    (hlim : Tendsto j atTop (𝓝 j₀)) :
    ∃ (φ : ℕ → ℕ) (Z : ℝ → MarkedSurface S), StrictMono φ ∧
      IsSurfaceFamily univ (fun t => (Z t).map) ∧ Z 0 = Y ∧ ∀ i : ℕ, Z (2⁻¹ ^ i) = X (φ i) := by
  have : CompactSpace Y.Carrier := Y.map.toHomeomorph.compactSpace
  choose j' hj' using fun n => exists_isStructure (relative Y (X n))
  have hI : IsStructure (relative Y Y) fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ := by
    rw [relative_self]
    exact isStructure_refl
  have hlim' : Tendsto j' atTop (𝓝 fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) := by
    refine tendsto_field_iff.2 <| tendsto_of_forall_tendstoOver
      (fun n => (hj' n).contDiffOn_coefficients) hI.contDiffOn_coefficients fun y => ?_
    obtain ⟨x, rfl⟩ := Y.map.surjective y
    exact exists_tendstoOver (Ψ := Y.map) (x := x) univ_mem (Y.map.isLocalDiffeomorph x)
      (J' := fun n _ => j n) (J'₀ := fun _ => j₀) (fun n r _ x _ v => (hj n).relative (hj' n) x v)
      (fun r _ x _ v => hj₀.relative hI x v) (fun n => (hj n).contDiffOn_coefficients)
      hj₀.contDiffOn_coefficients (tendsto_field_iff.1 hlim)
  obtain ⟨φ, c, hφ, hc, hc0, hci⟩ := exists_curve hj' hlim'
  refine ⟨φ, fun t => composed Y (c t), hφ, ?_, ?_, fun i => ?_⟩
  · exact hc.precomp (ψ := fun _ => Y.map) (Y.map.contMDiff.comp contMDiff_snd).contMDiffOn
      fun _ _ => Y.isOrientationPreservingOn
  · exact (congrArg (composed Y) hc0).trans (composed_refl Y)
  · exact (congrArg (composed Y) (hci i)).trans (composed_relative Y _)

end FurtherNotions
