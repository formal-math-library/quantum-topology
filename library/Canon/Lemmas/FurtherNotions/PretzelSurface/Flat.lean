import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.AlexanderOne.Chain.Linking
import Canon.Lemmas.Knot.SeifertMatrixAnnulus

/-!
# Flat surfaces bounded by round circles

Round circles of a plane that are centred on one line and bound a region form a link, and the
region is an oriented surface bounded by it.

## Main results

* `FurtherNotions.PlanarSurface.isOrientedSurface_flat`
* `FurtherNotions.PlanarSurface.ofCurves_zero`
-/

open scoped Manifold ContDiff Topology
open Knot

noncomputable section

namespace FurtherNotions.PlanarSurface

variable {n : ℕ} (a ρ s : Fin n → ℝ)

/-- A function that vanishes on the circle about `a i` of radius `ρ i`, and is positive inside it
for `s i = 1` and outside it for `s i = -1`. -/
def edge (i : Fin n) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s i * (ρ i ^ 2 - ((x 0 - a i) ^ 2 + x 1 ^ 2))

/-- The region of the plane on the chosen sides of all circles. -/
def flat : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ ∀ i, 0 ≤ edge a ρ s i x}

/-- The circles, directed as the boundary of the region. -/
def rim (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a i + ρ i * Real.cos t, s i * (ρ i * Real.sin t), 0]

variable {a ρ s}

/-- The velocity of the circles. -/
theorem hasDerivAt_rim (i : Fin n) (t : ℝ) :
    HasDerivAt (rim a ρ s i) !₂[-(ρ i * Real.sin t), s i * (ρ i * Real.cos t), 0] t := by
  refine hasDerivAt_euclidean_iff.2 fun j => ?_
  fin_cases j
  · exact (((Real.hasDerivAt_cos t).const_mul (ρ i)).const_add (a i)).congr_deriv (by simp)
  · exact ((Real.hasDerivAt_sin t).const_mul (ρ i)).const_mul (s i)
  · exact hasDerivAt_const _ _

/-- The circles are smooth. -/
theorem contDiff_rim (i : Fin n) : ContDiff ℝ ∞ (rim a ρ s i) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.mul (contDiff_const.mul Real.contDiff_sin)
  · exact contDiff_const

/-- The circles have period `2π`. -/
theorem periodic_rim (i : Fin n) : Function.Periodic (rim a ρ s i) (2 * Real.pi) := fun t => by
  simp [rim]

variable (hρ : ∀ i, 0 < ρ i) (hs : ∀ i, s i = 1 ∨ s i = -1)
  (hsep : ∀ i j x, i ≠ j → edge a ρ s i x = 0 → 0 < edge a ρ s j x)

include hs in
/-- The function of a circle vanishes on it. -/
theorem edge_rim (i : Fin n) (t : ℝ) : edge a ρ s i (rim a ρ s i t) = 0 := by
  have h := Real.cos_sq_add_sin_sq t
  have h1 : s i ^ 2 = 1 := by rcases hs i with h | h <;> simp [h]
  simp only [edge, rim]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, mul_pow, h1, one_mul]
  rw [← mul_add, h, mul_one, sub_self, mul_zero]

/-- The link of the circles. -/
def rimLink : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (rim a ρ s) contDiff_rim periodic_rim (fun i t h => by
    rw [(hasDerivAt_rim i t).deriv] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have hs0 : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    simp [(hρ i).ne', hs0] at h0 h1
    simpa [h0, h1] using Real.cos_sq_add_sin_sq t) fun i j u t h => by
    obtain rfl : i = j := by
      by_contra hij
      have h1 := hsep i j _ hij (edge_rim hs i u)
      rw [h, edge_rim hs j t] at h1
      exact h1.false
    refine ⟨rfl, unknotCurve_injective ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have hs0 : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    simp [rim, (hρ i).ne', hs0] at h0 h1
    simp [unknotCurve, h0, h1]

/-- The points of the link are those of the plane on one of the circles. -/
theorem mem_carrier_rimLink {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (rimLink hρ hs hsep).carrier ↔ x 2 = 0 ∧ ∃ i, edge a ρ s i x = 0 := by
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨rfl, i, edge_rim hs i t⟩
  · rintro ⟨h2, i, h⟩
    have hs0 : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    have hs1 : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
    have h1 : (x 0 - a i) ^ 2 + x 1 ^ 2 = ρ i ^ 2 :=
      (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hs0)).symm
    have hm : (!₂[(x 0 - a i) / ρ i, s i * x 1 / ρ i, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        planeCircle := by
      refine ⟨?_, rfl⟩
      have := (hρ i).ne'
      show ((x 0 - a i) / ρ i) ^ 2 + (s i * x 1 / ρ i) ^ 2 = 1
      field_simp
      linear_combination h1 + x 1 ^ 2 * hs1
    rw [← range_unknotCurve] at hm
    obtain ⟨t, ht⟩ := hm
    have h0 : Real.cos t = (x 0 - a i) / ρ i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
    have h1 : Real.sin t = s i * x 1 / ρ i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ht
    refine ⟨i, t, ?_⟩
    show rim a ρ s i t = x
    ext j
    fin_cases j
    · show a i + ρ i * Real.cos t = x 0
      rw [h0, mul_div_cancel₀ _ (hρ i).ne', add_sub_cancel]
    · show s i * (ρ i * Real.sin t) = x 1
      rw [h1, mul_div_cancel₀ _ (hρ i).ne', ← mul_assoc, hs1, one_mul]
    · exact h2.symm

/-- The functions of the circles are smooth. -/
theorem contDiff_edge (i : Fin n) : ContDiff ℝ ∞ (edge a ρ s i) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul
    (contDiff_const.sub ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)))

/-- The derivative of the function of a circle along a curve. -/
theorem hasDerivWithinAt_edge {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    {A : Set ℝ} {u : ℝ} (hw : HasDerivWithinAt γ w A u) (i : Fin n) :
    HasDerivWithinAt (fun r => edge a ρ s i (γ r))
      (-(2 * s i * ((γ u 0 - a i) * w 0 + γ u 1 * w 1))) A u := by
  have hc : ∀ k : Fin 3, HasDerivWithinAt (fun r => γ r k) (w k) A u := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt u hw
  exact (((((hc 0).sub_const (a i)).pow 2).add ((hc 1).pow 2)).const_sub (ρ i ^ 2)
    |>.const_mul (s i)).congr_deriv (by simp; ring)

/-- The differential of the function of a circle. -/
theorem mfderiv_edge (i : Fin n) (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (edge a ρ s i) p v =
      (-(2 * s i * ((p 0 - a i) * v 0 + p 1 * v 1)) : ℝ) := by
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivWithinAt (fun r : ℝ => p + r • v) v Set.univ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt.congr_deriv (one_smul _ _)
  have h2 := hasDerivWithinAt_edge (a := a) (ρ := ρ) (s := s) h1 i
  have h3 := ((contDiff_edge (a := a) (ρ := ρ) (s := s) i).differentiable (by simp)
    (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h1
  have h4 := h3.hasDerivAt Filter.univ_mem |>.unique (h2.hasDerivAt Filter.univ_mem)
  have h5 : fderiv ℝ (edge a ρ s i) p v = -(2 * s i * ((p 0 - a i) * v 0 + p 1 * v 1)) := by
    simpa using h4
  exact h5

/-- **The region is an oriented surface** bounded by the circles, if it is of some type. -/
theorem isOrientedSurface_flat {g : ℕ} (hg : Surface.IsOfType (flat a ρ s) g n 0) :
    IsSeifertMatrix.IsOrientedSurface (rimLink hρ hs hsep) (flat a ρ s)
      fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hopen : ∀ i, IsOpen {x | 0 < edge a ρ s i x} := fun i =>
    isOpen_lt continuous_const (contDiff_edge i).continuous
  have hz : ∀ p : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun p => by
    rw [mfderiv_coord_two]
    exact (by simp : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0)
  refine ⟨⟨g, hg⟩, fun p hp => ?_, fun p hp => ?_, contDiff_const, fun p _ => by simp,
    fun γ w hγ hw => ?_⟩
  · rw [Set.mem_sdiff, mem_carrier_rimLink] at hp
    have hpos : ∀ i, 0 < edge a ρ s i p := fun i =>
      lt_of_le_of_ne (hp.1.2 i) fun h => hp.2 ⟨hp.1.1, i, h.symm⟩
    refine isSurfaceAt_of_levelSet (U := ⋂ i, {x | 0 < edge a ρ s i x})
      (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) (isOpen_iInter_of_finite hopen)
      (Set.mem_iInter.2 hpos) contMDiff_coord_two.contMDiffOn (fun h => hz p (by rw [h]; rfl)) ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, flat]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i => (h.2 i).le⟩, h.2⟩⟩
  · rw [mem_carrier_rimLink] at hp
    obtain ⟨h2, i, hi⟩ := hp
    have hs0 : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    have hpi : (p 0 - a i) ^ 2 + p 1 ^ 2 = ρ i ^ 2 :=
      (sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left hs0)).symm
    refine isSurfaceWithEdgeAt_of_levelSet (U := ⋂ j, {x | j ≠ i → 0 < edge a ρ s j x})
      (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) (h := edge a ρ s i)
      (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
      (w := (!₂[p 0 - a i, p 1, 0] : EuclideanSpace ℝ (Fin 3)))
      (isOpen_iInter_of_finite fun j => ?_)
      (Set.mem_iInter.2 fun j hj => hsep i j p hj.symm hi) contMDiff_coord_two.contMDiffOn
      (contDiff_edge i).contMDiff.contMDiffOn (hz p) (mfderiv_coord_two _ _) (fun h => ?_) ?_ ?_
    · by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using hopen j
    · rw [mfderiv_edge] at h
      have h' : -(2 * s i * ((p 0 - a i) * (p 0 - a i) + p 1 * p 1)) = 0 := h
      rw [← sq, ← sq, hpi] at h'
      simp [hs0, (hρ i).ne'] at h'
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, flat]
      exact ⟨fun h => ⟨⟨h.1.1, h.1.2 i⟩, h.2⟩, fun h => ⟨⟨h.1.1, fun j =>
        if hj : j = i then hj ▸ h.1.2 else (h.2 j hj).le⟩, h.2⟩⟩
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_carrier_rimLink]
      refine ⟨fun h => ⟨⟨h.1.1, ?_⟩, h.2⟩, fun h => ⟨⟨h.1.1, i, h.1.2⟩, h.2⟩⟩
      obtain ⟨j, hj⟩ := h.1.2
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (h.2 j hji).ne'
  · have hw2 : w 2 = 0 := by
      have h1 : HasDerivWithinAt (fun r => γ r 2) (w 2) (Set.Ici 0) 0 :=
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivWithinAt (0 : ℝ) hw
      have h2 : HasDerivWithinAt (fun r => γ r 2) 0 (Set.Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
          (fun r hr => (hγ r hr).1) (hγ 0 le_rfl).1
      exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2
    refine ⟨by rw [inner_single_two, hw2, mul_zero], fun i t h0 => ?_⟩
    have h1 := nonpos_of_hasDerivWithinAt_Ici
      (hasDerivWithinAt_edge (a := a) (ρ := ρ) (s := s) hw i).neg fun r hr => by
        have h3 : edge a ρ s i (γ 0) = 0 := by
          rw [h0]
          exact edge_rim hs i t
        simpa [h3] using (hγ r hr).2 i
    have hd : deriv (rimLink hρ hs hsep i) t =
        !₂[-(ρ i * Real.sin t), s i * (ρ i * Real.cos t), 0] := (hasDerivAt_rim i t).deriv
    have hss : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
    have h4 : γ 0 = rim a ρ s i t := h0
    rw [hd, Matrix.det_fin_three]
    rw [h4] at h1
    simp [rim] at h1 ⊢
    linear_combination h1 / 2 - w 1 * (ρ i * Real.sin t) * hss

/-- Closed curves of the plane do not link their push-offs. -/
theorem ofCurves_zero {r : ℕ} {α : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ∀ i, ContDiff ℝ ∞ (α i)) (hp : ∀ i, Function.Periodic (α i) (2 * Real.pi))
    (h0 : ∀ i t, α i t 2 = 0) :
    IsSeifertMatrix.OfCurves (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) α 0 := by
  filter_upwards [self_mem_nhdsWithin] with ε hε i j
  have hK : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0} :=
    (convex_singleton (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  refine (AlexanderOne.Chain.curveLinkingNumber_eq_zero_of_convex hK (hα i)
    ((hα j).add contDiff_const) (hp i) (fun t => ?_) (h0 i) fun t => ?_).symm
  · show α j (t + 2 * Real.pi) + _ = α j t + _
    rw [hp j]
  · have h : (α j t + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = ε := by simp [h0 j t]
    rw [Set.mem_ofPred_eq, h]
    exact (Set.mem_Ioi.1 hε).ne'

end FurtherNotions.PlanarSurface
