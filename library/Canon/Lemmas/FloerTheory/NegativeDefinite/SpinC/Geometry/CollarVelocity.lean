/-
The unit field of the orbit time along two collars with the same lines.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.OrbitCollars
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The field of unit speed

Along the lines of collars with the same lines `s ∂ₛ = -s' ∂ₛ'`, so the multiple of either in
which the time grows at unit speed is one field off the missing point, without zeros.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitCollars.velocity`: the field.

## Main results

* `OrbitCollars.velocity_eq_neg_symm`: seen from the other end it is the opposite field.
-/

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace OrbitCollars

variable (D : OrbitCollars X M N)

/-- The image of a vector of the collar's product, with its components. -/
def lowVector (q : EuclideanHalfSpace 1 × M) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q
    ((c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))

/-- The differential of the collar is bijective. -/
theorem bijective_mfderiv_low (q : EuclideanHalfSpace 1 × M) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q) :=
  ((D.isLocalDiffeomorph_low q).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- A component other than zero gives a vector other than zero. -/
theorem lowVector_ne_zero (q : EuclideanHalfSpace 1 × M) {c : ℝ} (hc : c ≠ 0) :
    D.lowVector q c 0 ≠ 0 := fun h => hc <| by
  have h1 := (D.bijective_mfderiv_low q).1 (h.trans (map_zero _).symm)
  have h2 : c • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = (0 : EuclideanSpace ℝ (Fin 1)) :=
    congrArg Prod.fst h1
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h2

/-- Multiples of a component. -/
theorem lowVector_smul (q : EuclideanHalfSpace 1 × M) (a c : ℝ) :
    D.lowVector q (a * c) 0 = a • D.lowVector q c 0 := by
  have e : ((a * c) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) =
      a • (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :=
    Prod.ext (mul_smul a c _) (smul_zero a).symm
  show mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q _ = _
  rw [e]
  exact ContinuousLinearMap.map_smul _ a _

/-- **Where the collars meet their lines run oppositely.** -/
theorem lowVector_eq_neg {s : EuclideanHalfSpace 1} {y : M} {s' : EuclideanHalfSpace 1} {z : N}
    (h : D.low (s, y) = D.high (s', z)) :
    D.lowVector (s, y) (halfLineCoord s) 0 =
      -D.symm.lowVector (s', z) (halfLineCoord s') 0 := by
  obtain ⟨hs, hs', h3⟩ := D.scale h
  -- the velocity of a line through a point
  have key : ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
      {C : EuclideanHalfSpace 1 × L → X} (_ : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C) (l : L)
      {k : ℝ → ℝ} {t k' : ℝ} (_ : HasDerivAt k k' 1) (_ : k 1 = t) (_ : 0 < t),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun r => C (halfLineMk (k r), l)) 1
        ((mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) C (halfLineMk t, l)).comp
          ((((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
              (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))).comp
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) k'))) := by
    intro L _ _ C hC l k t k' hk hk1 ht
    subst hk1
    exact ((hC.mdifferentiableAt (by simp)).hasMFDerivAt).comp 1
      (((Manifold.hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 3) ht.le l).hasMFDerivAt
        (Ici_mem_nhds ht)).comp 1 hk.hasFDerivAt.hasMFDerivAt)
  have hl := key D.isLocalDiffeomorph_low.contMDiff y (k := fun r => halfLineCoord s * r)
    (t := halfLineCoord s) (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul (halfLineCoord s))
    (mul_one _) hs
  have hh := key D.isLocalDiffeomorph_high.contMDiff z (k := fun r => halfLineCoord s' / r)
    (t := halfLineCoord s') (k' := -halfLineCoord s') (by
      simpa using HasDerivAt.fun_div (hasDerivAt_const (1 : ℝ) (halfLineCoord s'))
        (hasDerivAt_id (1 : ℝ)) one_ne_zero) (div_one _) hs'
  have e := hasMFDerivAt_unique hl (hh.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with r hr using h3 r hr))
  have e1 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A 1) e
  rw [halfLineMk_coord, halfLineMk_coord] at e1
  have el : ((halfLineCoord s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 3))) = (((1 : ℝ →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))
          (((1 : ℝ →L[ℝ] ℝ).smulRight (halfLineCoord s)) 1) := Prod.ext (by simp) rfl
  have er : (((1 : ℝ →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))
          (((1 : ℝ →L[ℝ] ℝ).smulRight (-halfLineCoord s')) 1) =
      -((halfLineCoord s') • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 3))) := Prod.ext (by simp) neg_zero.symm
  show mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low (s, y) _ =
    -mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.high (s', z) _
  exact ((congrArg _ el).trans e1).trans ((congrArg _ er).trans (ContinuousLinearMap.map_neg _ _))

variable [Nonempty M] [Nonempty N]

open Classical in
/-- The field of unit speed, zero by neither collar at the missing point. -/
def velocity (x : X) : EuclideanSpace ℝ (Fin 4) :=
  if x ∈ range D.low then
    D.lowVector (D.lowInv x)
      (orbitSpeed (D.ratio (D.lowInv x).2) (halfLineCoord (D.lowInv x).1)) 0
  else -D.symm.lowVector (D.symm.lowInv x)
      (orbitSpeed (D.symm.ratio (D.symm.lowInv x).2) (halfLineCoord (D.symm.lowInv x).1)) 0

/-- The field in the collar of `M`. -/
theorem velocity_low (q : EuclideanHalfSpace 1 × M) :
    D.velocity (D.low q) =
      D.lowVector q (orbitSpeed (D.ratio q.2) (halfLineCoord q.1)) 0 := by
  rw [velocity, if_pos (mem_range_self q), lowInv_low]

/-- **Seen from the other end it is the opposite field.** -/
theorem velocity_eq_neg_symm {x : X} (hx : x ≠ D.centre) :
    D.velocity x = -D.symm.velocity x := by
  by_cases hl : x ∈ range D.low
  · by_cases hh : x ∈ range D.high
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      obtain ⟨⟨s', z⟩, h⟩ := hh
      rw [velocity_low, ← h, show D.high = D.symm.low from rfl, velocity_low]
      obtain ⟨hy, hz, hu⟩ := D.eq_of_low_eq_high h.symm
      obtain ⟨-, -, hr⟩ := D.across_symm hy
      rw [hz] at hr
      rw [hr]
      obtain ⟨hs, hs', -⟩ := D.scale h.symm
      set u := D.ratio y
      rw [show orbitSpeed u (halfLineCoord s) =
          orbitSpeed u (halfLineCoord s) / halfLineCoord s * halfLineCoord s by field_simp,
        lowVector_smul, D.lowVector_eq_neg h.symm, smul_neg, neg_inj, ← lowVector_smul]
      refine congrArg (fun c => D.symm.lowVector (s', z) c 0) ?_
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
      exact orbitSpeed_mul (D.ratio_pos hy) hu
    · rw [velocity, if_pos hl, velocity, if_neg (show x ∉ range D.symm.low from hh)]
      exact (neg_neg _).symm
  · rw [velocity, if_neg hl, velocity,
      if_pos (show x ∈ range D.symm.low from (D.mem_or x hx).resolve_left hl)]

/-- The field has no zero off the missing point. -/
theorem velocity_ne_zero {x : X} (hx : x ≠ D.centre) :
    D.velocity x ≠ 0 := by
  rcases D.mem_or x hx with h | h
  · obtain ⟨q, rfl⟩ := h
    rw [velocity_low]
    exact D.lowVector_ne_zero q
      (orbitSpeed_pos (D.ratio_nonneg _) (halfLineCoord_nonneg _)).ne'
  · rw [D.velocity_eq_neg_symm hx, neg_ne_zero]
    obtain ⟨q, rfl⟩ := h
    rw [show D.high = D.symm.low from rfl, velocity_low]
    exact D.symm.lowVector_ne_zero q
      (orbitSpeed_pos (D.symm.ratio_nonneg _) (halfLineCoord_nonneg _)).ne'

section Continuity

variable [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M]

omit [Nonempty M] [Nonempty N] in
/-- The images vary continuously. -/
theorem continuousAt_lowVector {Z : Type*} [TopologicalSpace Z] {b : Z → EuclideanHalfSpace 1 × M}
    {c : Z → ℝ} {v : Z → EuclideanSpace ℝ (Fin 3)} {z : Z} (hb : ContinuousAt b z)
    (hc : ContinuousAt c z)
    (hv : ContinuousAt (fun z => (⟨(b z).2, v z⟩ : TangentBundle (𝓡 3) M)) z) :
    ContinuousAt (fun z => (⟨D.low (b z), D.lowVector (b z) (c z) (v z)⟩ :
      TangentBundle (𝓡∂ 4) X)) z := by
  have hA : ContinuousAt (fun z => (⟨(b z).1, c z • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟩ :
      TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1))) z :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.continuousAt.comp
      ((continuous_fst.continuousAt.comp hb).prodMk (hc.smul continuousAt_const))
  exact (D.isLocalDiffeomorph_low.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp
    ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.continuousAt.comp (hA.prodMk hv))

variable [IsManifold (𝓡 3) ∞ N]

/-- The field is continuous on the collar of `M`. -/
theorem continuousAt_velocity_low [CompactSpace N] [T2Space X] {x : X} (hx : x ∈ range D.low) :
    ContinuousAt (fun x =>
      (⟨x, (D.velocity x : TangentSpace (𝓡∂ 4) x)⟩ : TangentBundle (𝓡∂ 4) X)) x := by
  have hc := (D.contMDiffAt_lowInv hx).continuousAt
  have hspeed : Continuous fun q : ℝ × ℝ => orbitSpeed q.1 q.2 := by
    unfold orbitSpeed
    have := continuous_orbitRoot
    fun_prop
  have hc2 : ContinuousAt (fun x => (D.lowInv x).2) x := continuous_snd.continuousAt.comp hc
  have hs : ContinuousAt (fun x => halfLineCoord (D.lowInv x).1) x :=
    continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp hc)
  have hu : ContinuousAt (fun x => D.ratio (D.lowInv x).2) x :=
    D.continuous_ratio.continuousAt.comp hc2
  have hsp : ContinuousAt
      (fun x => orbitSpeed (D.ratio (D.lowInv x).2) (halfLineCoord (D.lowInv x).1)) x :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => orbitSpeed q.1 q.2)
      (f := fun x => (D.ratio (D.lowInv x).2, halfLineCoord (D.lowInv x).1))
      hspeed.continuousAt (hu.prodMk hs)
  have hv : ContinuousAt (fun x => (⟨(D.lowInv x).2, 0⟩ : TangentBundle (𝓡 3) M)) x :=
    ContinuousAt.comp (g := fun y : M => (⟨y, 0⟩ : TangentBundle (𝓡 3) M))
      (f := fun x => (D.lowInv x).2) (Bundle.contMDiff_zeroSection (IB := 𝓡 3) ℝ
        (TangentSpace (𝓡 3) : M → Type _) (n := 0)).continuous.continuousAt hc2
  refine (D.continuousAt_lowVector (v := fun _ => 0) hc hsp hv).congr ?_
  filter_upwards [D.isOpen_range_low.mem_nhds hx] with x' hx'
  obtain ⟨q, rfl⟩ := hx'
  rw [lowInv_low, ← velocity_low]

/-- The field is continuous off the missing point. -/
theorem continuousOn_velocity [CompactSpace M] [CompactSpace N] [T2Space X] :
    ContinuousOn (fun x =>
      (⟨x, (D.velocity x : TangentSpace (𝓡∂ 4) x)⟩ : TangentBundle (𝓡∂ 4) X)) {D.centre}ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases D.mem_or x hx with h | h
  · exact D.continuousAt_velocity_low h
  · refine ((Manifold.continuousOn_tangent_neg fun x' hx' =>
      (D.symm.continuousAt_velocity_low hx').continuousWithinAt).continuousAt
        (D.symm.isOpen_range_low.mem_nhds h)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with x' hx'
    exact congrArg (TotalSpace.mk x') (D.velocity_eq_neg_symm hx').symm

end Continuity

end OrbitCollars

end FloerTheory.NegativeDefinite.SpinC

end
