import Canon.Lemmas.Knot.CrossingTwist.Surface

/-!
# Twisting surfaces around circles

Twisting a surface in `ℝ³` once around a circle that it misses adds `u uᵀ` to the matrix of linking
numbers of closed curves of the surface with their push-offs, where `u` lists their linking numbers
with the circle.  This can be repeated for several circles in disjoint balls.

## Main definitions

* `FurtherNotions.PlanarSurface.Realises`: a matrix belongs to curves of a surface that misses given
  circles.

## Main results

* `FurtherNotions.PlanarSurface.Realises.add_sum`: any number of twists around each of the circles.
-/

open scoped Manifold ContDiff Topology
open Knot Knot.CrossingTwist Set

noncomputable section

namespace FurtherNotions.PlanarSurface

variable {n g r : ℕ} {ι : Type*}

/-- There are a compact oriented surface of genus `g` in `ℝ³` with `n` boundary circles that misses
the closed curves `c k`, and smooth closed curves in it that have the linking numbers `u k` with
`c k` and the matrix `S` of linking numbers with their push-offs. -/
def Realises (n g : ℕ) (c : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (u : ι → Fin r → ℤ)
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)),
    IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F g n 0 ∧
      (∀ i, ContDiff ℝ ∞ (α i)) ∧ (∀ i, Function.Periodic (α i) (2 * Real.pi)) ∧
      (∀ i t, α i t ∈ F) ∧ (∀ k t, c k t ∉ F) ∧ (∀ k i, curveLinkingNumber (c k) (α i) = u k i) ∧
      IsSeifertMatrix.OfCurves ν α S

variable {c : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {u : ι → Fin r → ℤ} {S : Matrix (Fin r) (Fin r) ℤ}
  {U : Set (EuclideanSpace ℝ (Fin 3))}
  {h h' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The image of a link under a diffeomorphism of an open set. -/
theorem exists_link_image (hU : IsOpen U) (hh'h : LeftInvOn h' h U) (hh : ContDiffOn ℝ ∞ h U)
    (hdet : ∀ p ∈ U, 0 < (fderiv ℝ h p).det) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ∈ U) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, ∀ i t, L' i t = h (L i t) := by
  have hd : ∀ i t, ContDiffAt ℝ ∞ h (L i t) := fun i t => hh.contDiffAt (hU.mem_nhds (hL i t))
  refine ⟨Link.ofContDiff (fun i t => h (L i t)) (fun i => contDiff_iff_contDiffAt.2 fun t =>
    (hd i t).comp t (L.contDiff i).contDiffAt) (fun i t => congrArg h (L.periodic i t))
    (fun i t h0 => ?_) fun i j s t he => L.injective (hh'h.injOn (hL i s) (hL j t) he),
    fun i t => rfl⟩
  have h1 := (((hd i t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (((L.contDiff i).differentiable (by simp)) t).hasDerivAt).deriv
  rw [show deriv (h ∘ L i) t = 0 from h0] at h1
  exact L.deriv_ne_zero i t (((fderiv ℝ h (L i t)).toContinuousLinearEquivOfDetNeZero
    (hdet _ (hL i t)).ne').injective (by rw [map_zero]; exact h1.symm))

/-- **A diffeomorphism that changes linking numbers** changes the matrices accordingly. -/
theorem Realises.image {k : ι} (hU : U = (range (c k))ᶜ) (hUo : IsOpen U) (hhU : MapsTo h U U)
    (hh'U : MapsTo h' U U) (hh'h : LeftInvOn h' h U) (hhh' : LeftInvOn h h' U)
    (hh : ContDiffOn ℝ ∞ h U) (hh' : ContDiffOn ℝ ∞ h' U)
    (hdet : ∀ p ∈ U, 0 < (fderiv ℝ h p).det) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcp : ∀ j, Function.Periodic (c j) (2 * Real.pi)) (ε : ℤ)
    (hlk : ∀ α β : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      Function.Periodic α (2 * Real.pi) → Function.Periodic β (2 * Real.pi) →
      (∀ t, α t ∈ U) → (∀ t, β t ∈ U) → (∀ s t, α s ≠ β t) →
      curveLinkingNumber (fun t => h (α t)) (fun t => h (β t)) =
        curveLinkingNumber α β + ε * (curveLinkingNumber (c k) α * curveLinkingNumber (c k) β))
    (hcore : ∀ α : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ α →
      Function.Periodic α (2 * Real.pi) → (∀ t, α t ∈ U) →
      curveLinkingNumber (c k) (fun t => h (α t)) = curveLinkingNumber (c k) α)
    (hfix : ∀ j ≠ k, ∀ t, c j t ∈ U ∧ h (c j t) = c j t)
    (h0 : ∀ j ≠ k, curveLinkingNumber (c k) (c j) = 0) (H : Realises n g c u S) :
    Realises n g c u (S + ε • Matrix.vecMulVec (u k) (u k)) := by
  obtain ⟨L, F, ν, α, hF, hg, hα, hαp, hαF, hcF, hu, hS⟩ := H
  have hFU : F ⊆ U := fun p hp => by
    rw [hU]
    rintro ⟨t, rfl⟩
    exact hcF k t hp
  have hLF : ∀ i t, L i t ∈ F := fun i t =>
    mem_of_isSurfaceWithEdgeAt (hF.2.2.1 _ (Link.mem_carrier.2 ⟨i, t, rfl⟩))
      (Link.mem_carrier.2 ⟨i, t, rfl⟩)
  obtain ⟨L', hL'⟩ := exists_link_image hUo hh'h hh hdet L fun i t => hFU (hLF i t)
  obtain ⟨ν', hF', hpos⟩ := hF.exists_image hUo hhU hh'U hh'h hhh' hh hh' hdet hL' hFU
  refine ⟨L', h '' F, ν', fun i t => h (α i t), hF',
    hg.of_homeomorph (IsSeifertMatrix.imageHomeomorph hhU hh'h hh hh' hFU), fun i => ?_,
    fun i t => congrArg h (hαp i t), fun i t => mem_image_of_mem h (hαF i t), fun j t => ?_,
    fun j i => ?_, ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun t =>
      (hh.contDiffAt (hUo.mem_nhds (hFU (hαF i t)))).comp t (hα i).contDiffAt
  · rintro ⟨p, hp, he⟩
    by_cases hj : j = k
    · have h1 := hhU (hFU hp)
      rw [he, hU, hj] at h1
      exact h1 ⟨t, rfl⟩
    · obtain ⟨h1, h2⟩ := hfix j hj t
      exact hcF j t (hh'h.injOn (hFU hp) h1 (he.trans h2.symm) ▸ hp)
  · by_cases hj : j = k
    · rw [hj, hcore (α i) (hα i) (hαp i) fun t => hFU (hαF i t), hu]
    · have h1 := hlk (c j) (α i) (hc j) (hα i) (hcp j) (hαp i) (fun t => (hfix j hj t).1)
        (fun t => hFU (hαF i t)) fun s t he => hcF j s (he ▸ hαF i t)
      rw [h0 j hj, zero_mul, mul_zero, add_zero, hu] at h1
      simpa only [(hfix j hj _).2] using h1
  · have h1 := hS.image hUo hh ((hc k).of_le ENat.LEInfty.out) (hcp k)
      (hU ▸ disjoint_compl_right) ε hlk hF hFU hF' hpos hα hαp hαF
    simpa only [hu] using h1

/-! ### Twists in disjoint balls -/

variable {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (hinj : ∀ k, InjOn (φ k) Skein.standardBall)
  (hdet : ∀ k p, 0 < (fderiv ℝ (φ k) p).det)

/-- The circles of the twists in the balls `φ k`. -/
def coreCurve (k : ι) : ℝ → EuclideanSpace ℝ (Fin 3) := coreKnot (hφ k) (hinj k) (hdet k) 0

/-- **One twist in a ball**, in either direction, that does not meet the circles of the others. -/
theorem Realises.twist (k : ι) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hfar : ∀ j ≠ k, ∀ t, coreCurve hφ hinj hdet j t ∉ φ k '' supportSet)
    (hlk : ∀ j ≠ k,
      curveLinkingNumber (coreCurve hφ hinj hdet k) (coreCurve hφ hinj hdet j) = 0)
    (H : Realises n g (coreCurve hφ hinj hdet) u S) :
    Realises n g (coreCurve hφ hinj hdet) u (S + ε • Matrix.vecMulVec (u k) (u k)) := by
  have hr : range (coreCurve hφ hinj hdet k) = φ k '' coreSet :=
    range_coreKnot (hφ k) (hinj k) (hdet k)
  have hU : IsOpen (φ k '' coreSet)ᶜ := by
    rw [← hr]
    exact ((coreKnot (hφ k) (hinj k) (hdet k)).isCompact_range_component 0).isClosed.isOpen_compl
  rcases hε with rfl | rfl
  · refine H.image (k := k) (congrArg compl hr.symm) hU (h := ballTwist (φ k))
      (h' := ballUntwist (φ k)) (fun _ => ballTwist_notMem (hinj k))
      (fun _ => ballUntwist_notMem (hinj k)) (fun _ => ballUntwist_ballTwist (hinj k))
      (fun _ => ballTwist_ballUntwist (hinj k))
      (fun q hq => (contDiffAt_ballTwist (hφ k) (hinj k) (hdet k) hq).contDiffWithinAt)
      (fun q hq => (contDiffAt_ballUntwist (hφ k) (hinj k) (hdet k) hq).contDiffWithinAt)
      (fun _ => det_fderiv_ballTwist_pos (hφ k) (hinj k) (hdet k))
      (fun j => (coreKnot (hφ j) (hinj j) (hdet j)).contDiff 0)
      (fun j => (coreKnot (hφ j) (hinj j) (hdet j)).periodic 0) 1
      (fun α β hα hβ hpα hpβ hαc hβc hne => ?_)
      (fun α hα hp hαc => curveLinkingNumber_core_ballTwist (hφ k) (hinj k) (hdet k) hα hp hαc)
      (fun j hj t => ⟨fun h => hfar j hj t (image_mono coreSet_subset_supportSet h),
        ballTwist_eq_self (hinj k) (hfar j hj t)⟩) hlk
    rw [one_mul]
    exact curveLinkingNumber_ballTwist (hφ k) (hinj k) (hdet k) hα hβ hpα hpβ hne hαc hβc
  · refine H.image (k := k) (congrArg compl hr.symm) hU (h := ballUntwist (φ k))
      (h' := ballTwist (φ k)) (fun _ => ballUntwist_notMem (hinj k))
      (fun _ => ballTwist_notMem (hinj k)) (fun _ => ballTwist_ballUntwist (hinj k))
      (fun _ => ballUntwist_ballTwist (hinj k))
      (fun q hq => (contDiffAt_ballUntwist (hφ k) (hinj k) (hdet k) hq).contDiffWithinAt)
      (fun q hq => (contDiffAt_ballTwist (hφ k) (hinj k) (hdet k) hq).contDiffWithinAt)
      (fun _ => det_fderiv_ballUntwist_pos (hφ k) (hinj k) (hdet k))
      (fun j => (coreKnot (hφ j) (hinj j) (hdet j)).contDiff 0)
      (fun j => (coreKnot (hφ j) (hinj j) (hdet j)).periodic 0) (-1)
      (fun α β hα hβ hpα hpβ hαc hβc hne => ?_) (fun α hα hp hαc => ?_)
      (fun j hj t => ⟨fun h => hfar j hj t (image_mono coreSet_subset_supportSet h),
        inBall_eq_self (hinj k) (fun _ => untwistMap_eq_self) (hfar j hj t)⟩) hlk
    · rw [neg_one_mul, ← sub_eq_add_neg]
      exact curveLinkingNumber_ballUntwist (hφ k) (hinj k) (hdet k) hα hβ hpα hpβ hne hαc hβc
    · have h1 := curveLinkingNumber_core_ballTwist (hφ k) (hinj k) (hdet k)
        (α := fun t => ballUntwist (φ k) (α t))
        (contDiff_iff_contDiffAt.2 fun t =>
          (contDiffAt_ballUntwist (hφ k) (hinj k) (hdet k) (hαc t)).comp t hα.contDiffAt)
        (fun t => congrArg _ (hp t)) fun t => ballUntwist_notMem (hinj k) (hαc t)
      simp only [ballTwist_ballUntwist (hinj k) (hαc _)] at h1
      exact h1.symm

variable (hfar : ∀ j k, j ≠ k → ∀ t, coreCurve hφ hinj hdet j t ∉ φ k '' supportSet)
  (hlk : ∀ j k, j ≠ k →
    curveLinkingNumber (coreCurve hφ hinj hdet k) (coreCurve hφ hinj hdet j) = 0)

include hfar hlk

/-- Any number of twists in one ball. -/
theorem Realises.add_zsmul (k : ι) (t : ℤ) (H : Realises n g (coreCurve hφ hinj hdet) u S) :
    Realises n g (coreCurve hφ hinj hdet) u (S + t • Matrix.vecMulVec (u k) (u k)) := by
  induction t using Int.induction_on with
  | zero => simpa using H
  | succ t ih =>
    have h := ih.twist hφ hinj hdet k (Or.inl rfl) (fun j => hfar j k) fun j => hlk j k
    rwa [add_assoc, ← add_smul] at h
  | pred t ih =>
    have h := ih.twist hφ hinj hdet k (Or.inr rfl) (fun j => hfar j k) fun j => hlk j k
    rwa [add_assoc, ← add_smul] at h

/-- **Any numbers of twists in the balls.** -/
theorem Realises.add_sum [Fintype ι] (t : ι → ℤ)
    (H : Realises n g (coreCurve hφ hinj hdet) u S) :
    Realises n g (coreCurve hφ hinj hdet) u
      (S + ∑ k, t k • Matrix.vecMulVec (u k) (u k)) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simpa using H
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, add_comm (t k • _), ← add_assoc]
    exact ih.add_zsmul hφ hinj hdet hfar hlk k (t k)

end FurtherNotions.PlanarSurface
