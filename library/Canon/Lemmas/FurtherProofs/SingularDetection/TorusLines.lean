/-
Dual lines of a curve which crosses several tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CollarLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineHomotopy
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.TorusLine
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing

/-!
# Dual lines of a curve which crosses several tori

A curve crosses each of several disjoint tori once.  Then it has a dual line which is the standard
line over each torus, up to the exchange of the two circles.

## Main result

* `FurtherProofs.SingularDetection.exists_isLineOf_torusLine`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function

noncomputable section

namespace FurtherProofs.SingularDetection

open FarTopology.Excision (torusAngles)
open InstantonKnot (IsLineOf)
open InstantonKnot.Official (HasSameSign exists_isLineOf_prod)
open Orbifold (torusLine isLineOf_torusLine)

/-- A linear map onto the complex plane has independent values at two vectors which span. -/
theorem im_conj_mul_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] ℂ}
    (hL : Surjective L) {v v' : V} (h : ∀ u, ∃ r r' : ℝ, u = r • v + r' • v') :
    (conj (L v) * L v').im ≠ 0 := fun h0 => by
  have h1 (z w : ℂ) : (conj z * w).im = z.re * w.im - z.im * w.re := by simp [Complex.mul_im]; ring
  have h2 (z : ℂ) : (conj (L v) * z).im = 0 ∧ (conj (L v') * z).im = 0 := by
    obtain ⟨u, rfl⟩ := hL z
    obtain ⟨r, r', rfl⟩ := h u
    rw [h1] at h0
    simp only [map_add, map_smul, h1, Complex.add_im, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨by linear_combination r' * h0, by linear_combination -r * h0⟩
  have h3 {v : V} (h : ∀ z, (conj (L v) * z).im = 0) : L v = 0 := by
    have h4 := h 1
    have h5 := h Complex.I
    simp at h4 h5
    exact Complex.ext h5 h4
  obtain ⟨u, hu⟩ := hL 1
  obtain ⟨r, r', rfl⟩ := h u
  simp [h3 fun z => (h2 z).1, h3 fun z => (h2 z).2] at hu

/-- The standard line of the torus, or that with the two circles exchanged, has the same sign as a
line which is dual to the same point. -/
theorem hasSameSign_or_hasSameSign {p : Manifold.FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hp : IsLineOf (𝓡 2) (torusAngles ⁻¹' {1}) p) {s : Manifold.FlatTorus 2}
    (hs : torusAngles s = 1) :
    HasSameSign (fun s => torusLine (torusAngles s) 0 1) (fun s => p s 0 1) s ∨
      HasSameSign (fun s => torusLine (torusAngles s).swap 0 1) (fun s => p s 0 1) s := by
  let K (z : Circle × Circle) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun z => torusLine z 0 1) z
  have hK (z : Circle × Circle) :
      HasMFDerivAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun z => torusLine z 0 1) z (K z) :=
    ((isLineOf_torusLine.contMDiff 0 1).mdifferentiableAt (by simp)).hasMFDerivAt
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusAngles s
  have hD : HasMFDerivAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusAngles s D :=
    (torusAngles.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD' : Bijective D := (torusAngles.mfderivToContinuousLinearEquiv (by simp) s).bijective
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => torusLine (torusAngles s) 0 1) s
      ((K (torusAngles s)).comp D) := HasMFDerivAt.comp s (hK _) hD
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => torusLine (torusAngles s).swap 0 1) s
      ((K (torusAngles s).swap).comp (((ContinuousLinearMap.snd ℝ _ _).prod
        (ContinuousLinearMap.fst ℝ _ _)).comp D)) :=
    HasMFDerivAt.comp s (hK _) (((hasMFDerivAt_snd _).prodMk (hasMFDerivAt_fst _)).comp s hD)
  have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => p s 0 1) s _ :=
    ((hp.contMDiff 0 1).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hs] at h1 h2
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨v, hv⟩ := hD'.2 (e, 0)
  obtain ⟨v', hv'⟩ := hD'.2 (0, e)
  have h4 (u : EuclideanSpace ℝ (Fin 2)) : ∃ r r' : ℝ, u = r • v + r' • v' := by
    refine ⟨(D u).1 0, (D u).2 0, hD'.1 ?_⟩
    rw [map_add, map_smul, map_smul, hv, hv']
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [e]
  have h5 := im_conj_mul_ne_zero (L := ((K 1).comp D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ))
    ((isLineOf_torusLine.surjective_mfderiv 1 rfl).comp hD'.2) h4
  have h6 := im_conj_mul_ne_zero (L := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun s => p s 0 1) s : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ))
    (hp.surjective_mfderiv s hs) h4
  rcases (mul_ne_zero h5 h6).lt_or_gt with h | h
  · refine .inr ⟨_, _, v, v', h2, h3, ?_⟩
    have h7 : K (Prod.swap 1) (D v).swap = K 1 (D v') := by
      rw [hv, hv']
      rfl
    have h8 : K (Prod.swap 1) (D v').swap = K 1 (D v) := by
      rw [hv, hv']
      rfl
    have h9 (z w : ℂ) : (conj z * w).im = -(conj w * z).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h10 := neg_pos.2 h
    rw [← neg_mul, ← h9] at h10
    refine h10.trans_eq (congrArg₂ (fun z w => (conj z * w).im * _) h7.symm h8.symm)
  · exact .inl ⟨_, _, v, v', h1, h3, h⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {w : Set Y} {L₀ : Y → Matrix (Fin 2) (Fin 2) ℂ}

/-- The dual line may be changed in the collar of one torus. -/
theorem exists_isLineOf_collar (hL : IsLineOf (𝓡 3) w L₀) {u : (Circle × Circle) × ℝ → Y}
    (hu : Injective u) (hus : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (hw : u ⁻¹' w = {1} ×ˢ univ) (c : ℝ) :
    ∃ L, IsLineOf (𝓡 3) w L ∧ ((∀ z x, |x| ≤ c → L (u (z, x)) = torusLine z) ∨
      ∀ z x, |x| ≤ c → L (u (z, x)) = torusLine z.swap) ∧ ∀ y ∉ range u, L y = L₀ y := by
  let G := torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have h1 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u ∘ G) := fun p =>
    (G.isLocalDiffeomorph p).comp _ _ (hus _)
  have h2 : u ∘ G ⁻¹' w = (torusAngles ⁻¹' {1}) ×ˢ univ := by
    rw [preimage_comp, hw]
    rfl
  have h3 : (torusAngles ⁻¹' {1}).Finite :=
    (finite_singleton 1).preimage torusAngles.injective.injOn
  have h4 {e : Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle}
      (he : e ⁻¹' {1} = torusAngles ⁻¹' {1})
      (h : ∀ s ∈ torusAngles ⁻¹' {1}, HasSameSign (fun s => torusLine (e s) 0 1)
        (fun s => L₀ ((u ∘ G) (s, 0)) 0 1) s) :
      ∃ L, IsLineOf (𝓡 3) w L ∧ (∀ s x, |x| ≤ c → L ((u ∘ G) (s, x)) = torusLine (e s)) ∧
        ∀ y ∉ range u, L y = L₀ y := by
    have h5 := isLineOf_torusLine.comp e.contMDiff fun x _ =>
      (e.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rw [he] at h5
    obtain ⟨F, hF, h6, h7⟩ := exists_isLineOf_prod h3 h5 (hL.slice h1 h2 0) h
    obtain ⟨L, hL', h8, h9⟩ := hL.exists_homotopic_along h1 (hu.comp G.injective) h2 (abs_nonneg c)
      hF.contMDiff (hF.slice (u := id) (Diffeomorph.refl _ _ _).isLocalDiffeomorph rfl) h6 h7
    exact ⟨L, hL', fun s x hx => h8 s x (hx.trans (le_abs_self c)),
      fun y hy => h9 y fun ⟨p, hp⟩ => hy ⟨G p, hp⟩⟩
  have h5 {s : Manifold.FlatTorus 2} (hs : s ∈ torusAngles ⁻¹' {1}) : s = torusAngles.symm 1 :=
    (torusAngles.symm_apply_apply s).symm.trans (congrArg _ hs)
  rcases hasSameSign_or_hasSameSign (hL.slice h1 h2 0) (torusAngles.apply_symm_apply 1) with h | h
  · obtain ⟨L, hL', h6, h7⟩ := h4 (e := torusAngles) rfl fun s hs => h5 hs ▸ h
    refine ⟨L, hL', .inl fun z x hx => ?_, h7⟩
    obtain ⟨s, rfl⟩ := torusAngles.surjective z
    exact h6 s x hx
  · obtain ⟨L, hL', h6, h7⟩ := h4 (e := torusAngles.trans (.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞))
      (ext fun s => Prod.swap_eq_iff_eq_swap) fun s hs => h5 hs ▸ h
    refine ⟨L, hL', .inr fun z x hx => ?_, h7⟩
    obtain ⟨s, rfl⟩ := torusAngles.surjective z
    exact h6 s x hx

/-- A curve which crosses disjoint tori once has a dual line which is the same over all of them, up
to the exchange of the two circles. -/
theorem exists_isLineOf_torusLine (hL : IsLineOf (𝓡 3) w L₀) {ι : Type} [Finite ι]
    {u : ι → (Circle × Circle) × ℝ → Y} (hu : ∀ i, Injective (u i))
    (hus : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u i))
    (hd : Pairwise fun i k => Disjoint (range (u i)) (range (u k)))
    (hw : ∀ i, u i ⁻¹' w = {1} ×ˢ univ) (c : ℝ) :
    ∃ L, IsLineOf (𝓡 3) w L ∧ ∀ i, (∀ z x, |x| ≤ c → L (u i (z, x)) = torusLine z) ∨
      ∀ z x, |x| ≤ c → L (u i (z, x)) = torusLine z.swap := by
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ L, IsLineOf (𝓡 3) w L ∧
      ∀ i ∈ s, (∀ z x, |x| ≤ c → L (u i (z, x)) = torusLine z) ∨
        ∀ z x, |x| ≤ c → L (u i (z, x)) = torusLine z.swap by
    simpa using h Finset.univ
  classical
  refine fun s => s.induction_on ⟨L₀, hL, by simp⟩ fun j s hj ⟨L, hL, h⟩ => ?_
  obtain ⟨L', hL', h1, h2⟩ := exists_isLineOf_collar hL (hu j) (hus j) (hw j) c
  refine ⟨L', hL', fun i hi => ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · exact h1
  · have h3 (p) : L' (u i p) = L (u i p) :=
      h2 _ (disjoint_left.1 (hd hij) (mem_range_self p))
    simpa only [h3] using h i (Finset.mem_of_mem_insert_of_ne hi hij)

end FurtherProofs.SingularDetection
