/-
Tubes of the exterior of a surgery, read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpaceChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink

/-!
# Tubes of the exterior in space

Tubes in the result of a surgery that avoid the cores and the added point are tubes of space.  A
field turned over in such a tube of one knot changes its degree on a spanning chain of a component
by the linking number of the knot, run backwards, with that component.

## Main results

* `FurtherTheory.ChargeChern.isTubeSystem_exteriorCoord`
* `FurtherTheory.ChargeChern.pullVector_exteriorCoord`
* `FurtherTheory.ChargeChern.exists_hasDegree_twist_knot`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Metric Canon Canon.FieldDegree

namespace FurtherTheory.ChargeChern

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sum of the linking cocycles of a link of one component, run backwards, on a boundary cycle
of tubes off it is minus the linking number with the component. -/
theorem sum_linkingCocycle_tubeBoundary {C L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (hτ : L.IsOpenTubeFamily τ) (hC : C.numComponents = 1)
    (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)
    (hoff : ∀ a t, ∀ z : ℂ, ‖z‖ ≤ r → τ a (t, z) ∈ C.complement) {d : ℝ → E3}
    (hd : ∀ j t, C.curve j t = d (-t)) (h : Canon.AreDisjointLoops d (L.curve i))
    {y : singularChains C.complement 1}
    (hy : pushChain (subtypeInclusion C.complement) 1 y = tubeBoundary hτ i c r) :
    ∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y) =
      -Canon.linkingNumber h := by
  have hr' : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * (r : ℂ)‖ ≤ r := fun s hs => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.1,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left hr.le hs.2
  have hnr : ∀ t : ℝ, ‖(r : ℂ) * unitPoint t‖ = r := fun t => by
    rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hlong : ∀ j, Canon.AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (C.curve j) := fun j =>
    { contDiff_left := ((hτ.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      contDiff_right := (C.smooth j).of_le (by simp)
      periodic_left := fun t => hτ.periodic i t _
      periodic_right := C.periodic j
      apply_ne := fun a b e => hoff i a _ (by simpa using hr' 1 ⟨zero_le_one, le_rfl⟩)
        (mem_iUnion.2 ⟨j, b, e.symm⟩) }
  have hmer : ∀ j k, evalChain (C.linkingCocycle k) (pushChain C.complementMap 1
      (chainRestriction C.complement 1 (tubeMeridianChain hτ j r))) = 0 := fun j k => by
    have hm : ∀ s : ℝ, ∀ t : ℝ, τ j (0, (s * r : ℝ) * unitPoint t) ∈ C.complement →
        ∀ b, C.curve k b ≠ τ j (0, (s * r : ℝ) * unitPoint t) := fun s t hs b e =>
      hs (mem_iUnion.2 ⟨k, b, e⟩)
    have h1 : Canon.AreDisjointLoops (fun t => τ j (0, (r : ℂ) * unitPoint t)) (C.curve k) :=
      { contDiff_left := ((hτ.smooth j).comp (contDiff_const.prodMk
          (contDiff_const.mul contDiff_unitPoint))).of_le (by simp)
        contDiff_right := (C.smooth k).of_le (by simp)
        periodic_left := fun t => by simp [unitPoint, mul_add, Circle.periodic_exp _]
        periodic_right := C.periodic k
        apply_ne := fun a b e => hoff j 0 _ (hnr a).le (mem_iUnion.2 ⟨k, b, e.symm⟩) }
    have h0 : Canon.AreDisjointLoops (C.curve k) fun _ => τ j (0, 0) :=
      { contDiff_left := (C.smooth k).of_le (by simp)
        contDiff_right := contDiff_const
        periodic_left := C.periodic k
        periodic_right := fun _ => rfl
        apply_ne := fun a _ e => hoff j 0 0 (by simpa using hr.le) (mem_iUnion.2 ⟨k, a, e⟩) }
    rw [tubeMeridianChain, evalChain_linkingCocycle_curveEdge _ (fun t => hoff j 0 _ (hnr t).le) h1,
      linkingNumber_comm h1.symm, ← GridPolygon.linkingNumber_eq_of_deformation h0 h1.symm
        (H := fun u t => τ j (0, ((max 0 (min 1 u) * r : ℝ) : ℂ) * unitPoint t))
        ((hτ.smooth j).continuous.comp (by unfold unitPoint; fun_prop))
        (fun u => by simp [unitPoint]) (fun t => by simp) (fun t => by simp)
        fun u t b e => hm _ t (hoff j 0 _ (by
          rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (le_max_left _ _) hr.le)]
          exact mul_le_of_le_one_left hr.le (max_le zero_le_one (min_le_left _ _)))) b e]
    simp [Canon.linkingNumber, gaussLinkingIntegral, Matrix.det_fin_three]
  have hj : ∀ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1
      (chainRestriction C.complement 1 (tubeLongitudeChain hτ i r))) =
        -Canon.linkingNumber h := fun j => by
    have hCL : Canon.AreDisjointLoops (C.curve j) (L.curve i) := by
      rw [show C.curve j = fun t => d (-t) from funext (hd j)]
      exact h.symm.comp_neg_right.symm
    rw [tubeLongitudeChain, evalChain_linkingCocycle_curveEdge _
      (fun t => hoff i t _ (by simpa using hr' 1 ⟨zero_le_one, le_rfl⟩)) (hlong j),
      linkingNumber_comm (hlong j).symm, Canon.Link.linkingNumber_longitude_eq_of_thin hτ
        (fun t s hs => hoff i t _ (hr' s hs)) hCL (hlong j).symm]
    revert hCL
    rw [show C.curve j = fun t => d (-t) from funext (hd j)]
    intro hCL
    rw [linkingNumber_comm hCL.symm, linkingNumber_comp_neg_right h.symm, linkingNumber_comm h]
  rw [← Canon.chainRestriction_pushChain C.complement y, hy]
  simp only [tubeBoundary, map_add, map_sum, map_zsmul, hmer, smul_zero, Finset.sum_const_zero,
    add_zero, hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC, one_smul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ) {n : ℕ}
  {T : Fin n → ℝ × ℂ → M} (hT : IsTubeSystem T) (hmem : ∀ j p, T j p ∈ exteriorDomain ψ σ)
include g hT hmem

/-- Tubes off the cores and the added point are tubes of space. -/
theorem isTubeSystem_exteriorCoord : IsTubeSystem fun j p => g.exteriorCoord (T j p) where
  isLocalDiffeomorph j p :=
    (hT.isLocalDiffeomorph j p).comp (hg := (g.exteriorCoord_spec (hmem j p)).2.2.1)
  periodic j t z := congrArg g.exteriorCoord (hT.periodic j t z)
  eq_imp i j p q e := hT.eq_imp i j p q (by
    rw [← (g.exteriorCoord_spec (hmem i p)).2.1, e, (g.exteriorCoord_spec (hmem j q)).2.1])

/-- A field read in space on tubes of space, from its value in the tubes. -/
theorem pullVector_exteriorCoord {s : ∀ x : M, TangentSpace (𝓡 3) x} (j : Fin n) (p : ℝ × ℂ)
    {w : ℝ × ℂ} (hs : (s (T j p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p w) :
    pullVector (ψ ∘ toSphereThree) s (g.exteriorCoord (T j p)) =
      fderiv ℝ (fun q => g.exteriorCoord (T j q)) p w := by
  obtain ⟨h1, h2, h3, -⟩ := g.exteriorCoord_spec (hmem j p)
  rw [g.pullVector_eq_differential s h1, h2]
  have hcomp := differential_comp (I := 𝓘(ℝ, ℝ × ℂ)) (J := 𝓡 3) (K := 𝓡 3) (g := g.exteriorCoord)
    (f := T j) (x := p) (h3.mdifferentiableAt (by simp))
    ((hT.isLocalDiffeomorph j p).mdifferentiableAt (by simp))
  have he : fderiv ℝ (fun q => g.exteriorCoord (T j q)) p =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g.exteriorCoord ∘ T j) p := by
    rw [differential, mfderiv_eq_fderiv]
    rfl
  rw [he, hcomp, ContinuousLinearMap.comp_apply]
  exact congrArg _ hs

omit hT hmem in
/-- **A twist in the exterior changes the degree by the linking number.**  A field which runs
along a thin tube of the exterior and is turned over there changes its degree on a chain bounded
by a boundary cycle of the surgery by the linking number of the knot, run backwards, with the
component. -/
theorem exists_hasDegree_twist_knot {T : Fin 1 → ℝ × ℂ → M} (hT : IsTubeSystem T)
    (hmem : ∀ j p, T j p ∈ exteriorDomain ψ σ) (i : Fin L.numComponents)
    (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)
    (hoff : ∀ a (q : ℝ × ℂ), ‖q.2‖ < 2 * r → ∀ j p, σ a q ≠ T j p)
    (u v : NonsingularVectorField 3 M) {a : ℝ} (ha : 0 < a)
    (hu : ∀ j p, (u (T j p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (a, 0))
    (hv : ∀ j (p : ℝ × ℂ), (v (T j p) : E3) =
      Real.cos (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (a, 0) +
        Real.sin (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (0, p.2))
    (hvu : ∀ x, (∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 → x ≠ T j p) → (v x : E3) = (u x : E3))
    {d : ℝ → E3} (hd : ∀ t, g.exteriorCoord (T 0 (t, 0)) = d (-t))
    (h : Canon.AreDisjointLoops d (L.curve i))
    {S₀ : singularChains E3 2} (hS₀ : S₀ ∈ chainsWithin L.complement 2)
    (hS₀b : singularBoundary E3 1 S₀ = tubeBoundary g.tubes i c r) :
    ∃ S ∈ chainsWithin L.complement 2, singularBoundary E3 1 S = tubeBoundary g.tubes i c r ∧
      HasDegree (degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) fun q => v q) 2 S) -
        degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) fun q => u q) 2 S))
        (Canon.linkingNumber h) := by
  have hK := isTubeSystem_exteriorCoord g hT hmem
  have hin : ∀ j p, g.exteriorCoord (T j p) ∈ L.complement := fun j p =>
    (g.exteriorCoord_spec (hmem j p)).1
  have hout : ∀ x ∈ Canon.Link.thinCollar τ (2 * r), ∀ j p, x ≠ g.exteriorCoord (T j p) :=
      fun x hx j p e => by
    obtain ⟨a, q, hq, hσ⟩ := g.exists_solid_eq_of_mem_thinCollar hx
    exact hoff a q hq j p (hσ.trans (by rw [e, (g.exteriorCoord_spec (hmem j p)).2.1]))
  have hthin : ∀ a t, ∀ z : ℂ, ‖z‖ ≤ r → τ a (t, z) ∈ hK.coreLink.complement :=
      fun a t z hz he => by
    obtain ⟨j, b, e⟩ := mem_iUnion.1 he
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hin j (b, 0) (mem_iUnion.2 ⟨a, t, (g.tubes.core a t).symm.trans e.symm⟩)
    · exact hout _ ⟨a, (t, z), hz0, by linarith, rfl⟩ j (b, 0) e.symm
  have hzc : tubeBoundary g.tubes i c r ∈ chainsWithin (L.complement \ ⋃ j,
      (fun p => g.exteriorCoord (T j p)) '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4))) 1 := by
    refine chainsWithin_mono ?_ (g.tubes.tubeBoundary_mem_thinCollar i c hr
      (show r < 2 * r by linarith))
    intro x hx
    refine ⟨?_, fun hm => ?_⟩
    · obtain ⟨a, ⟨t, z⟩, hz, -, rfl⟩ := hx
      exact g.tubes.apply_notMem_image t hz
    · obtain ⟨j, p, -, e⟩ := mem_iUnion.1 hm
      exact hout x hx j p e.symm
  have hsub : Canon.Link.thinCollar τ (2 * r) ⊆ hK.coreLink.complement := fun x hx hm => by
    obtain ⟨j, b, e⟩ := mem_iUnion.1 hm
    exact hout x hx j (b, 0) e.symm
  obtain ⟨y, hy⟩ : ∃ y : singularChains hK.coreLink.complement 1,
      pushChain (subtypeInclusion _) 1 y = tubeBoundary g.tubes i c r :=
    ⟨_, pushChain_chainRestriction (chainsWithin_mono hsub
      (g.tubes.tubeBoundary_mem_thinCollar i c hr (show r < 2 * r by linarith)))⟩
  obtain ⟨S, hS, hSb, hdeg⟩ := exists_hasDegree_twist hK.coreLink hK.isOpenTubeFamily
    (g.continuousOn_pullVector u.continuous_toFun) (g.continuousOn_pullVector v.continuous_toFun)
    (fun x hx => (g.pullVector_eq_zero_iff _ hx).not.2 (u.ne_zero _))
    (fun x hx => (g.pullVector_eq_zero_iff _ hx).not.2 (v.ne_zero _))
    (fun j t z _ => hin j (t, z)) ha
    (fun j t z _ => pullVector_exteriorCoord g hT hmem j (t, z) (hu j (t, z)))
    (fun j t z _ => by
      rw [pullVector_exteriorCoord g hT hmem j (t, z) (hu j (t, z))]
      refine (pullVector_exteriorCoord g hT hmem j (t, z)
        (w := Real.cos (π * max 0 (min 1 (3 - 4 * ‖z‖))) • (a, (0 : ℂ)) +
          Real.sin (π * max 0 (min 1 (3 - 4 * ‖z‖))) • ((0 : ℝ), z)) ?_).trans ?_
      · rw [map_add, map_smul, map_smul]
        exact hv j (t, z)
      · simp only [map_add, map_smul])
    (fun x hx hne => congrArg (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x).inverse
      (hvu _ fun j p hp e => hne j p.1 p.2 hp (by
        rw [← g.exteriorCoord_apply hx]
        exact congrArg g.exteriorCoord e)))
    y hy hzc hS₀ hS₀b
  refine ⟨S, hS, hSb, ?_⟩
  rwa [sum_linkingCocycle_tubeBoundary g.tubes rfl i c hr hthin (fun j t => ?_) h hy,
    neg_neg] at hdeg
  show g.exteriorCoord (T j (t, 0)) = _
  rw [Subsingleton.elim (α := Fin 1) j 0, hd]

end FurtherTheory.ChargeChern
