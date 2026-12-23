/-
The curve which is dual to the restriction of a line to a slice.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwistedSurface

/-!
# The curve of a slice

A bundle over the product of a twisted surface and a torus is given by a line.  Its restriction to a
slice is dual to a curve, which consists of a fibre of the projection to the surface and of circles
in the surface.

## Main result

* `FurtherProofs.InstantonKnot.IsCircleSystem.exists_isLineOf`: the line is dual to the curve.
-/

open scoped Manifold ContDiff ComplexConjugate Matrix
open Set Manifold Function Manifold.FlatTorus

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of two local diffeomorphisms is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_prodMap {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞} {f g : M → N} {x y : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hg : IsLocalDiffeomorphAt I J n g y) :
    IsLocalDiffeomorphAt (I.prod I) (J.prod J) n (Prod.map f g) (x, y) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := hf
  obtain ⟨Ψ, hΨ, hΨ'⟩ := hg
  exact ⟨⟨Φ.toPartialEquiv.prod Ψ.toPartialEquiv, Φ.open_source.prod Ψ.open_source,
    Φ.open_target.prod Ψ.open_target, Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun,
    Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun⟩, ⟨hΦ, hΨ⟩,
    fun q (hq : q.1 ∈ Φ.source ∧ q.2 ∈ Ψ.source) => Prod.ext (hΦ' hq.1) (hΨ' hq.2)⟩

/-- The product of two circles is the torus, also if the second one is turned. -/
theorem isLocalDiffeomorph_torusPoint_add (t : AddCircle (1 : ℝ)) :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ fun q : FlatTorus 1 × FlatTorus 1 =>
      torusPoint q.1 t + secondCircle q.2 := fun q => by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨y, hy⟩ := proj_surjective q.1
  obtain ⟨y', hy'⟩ := proj_surjective q.2
  obtain rfl : (proj y, proj y') = q := Prod.ext hy hy'
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (.funUnique (Fin 1) ℝ ℝ)
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e.prodCongr e).trans ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm)
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map proj proj)
    (isLocalDiffeomorphAt_prodMap (isLocalDiffeomorph_proj ∞ y) (isLocalDiffeomorph_proj ∞ y')) ?_
  rw [show (fun q : FlatTorus 1 × FlatTorus 1 =>
      torusPoint q.1 (t : AddCircle (1 : ℝ)) + secondCircle q.2) ∘ Prod.map proj proj =
        (proj ∘ euclideanAddLeft (.single 1 t)) ∘ L from funext fun y => ?_]
  · have h1 : IsLocalDiffeomorphAt _ _ ∞ L (y, y') := L.toDiffeomorph.isLocalDiffeomorph (y, y')
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
    exact IsLocalDiffeomorphAt.comp
      (H₁ := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (𝓡 2) (FlatTorus 2) h1
      (((euclideanAddLeft (.single 1 t)).isLocalDiffeomorph _).comp (𝓡 2) (FlatTorus 2)
        (isLocalDiffeomorph_proj ∞ _))
  · refine (congrArg₂ (· + ·) (torusPoint_proj _ _) (secondCircle_proj _)).trans
      ((proj_add _ _).symm.trans (congrArg proj ?_))
    ext i
    show _ = (EuclideanSpace.single 1 t + L y : EuclideanSpace ℝ (Fin 2)) i
    fin_cases i <;> simp [L, e]

variable {E H B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {m : ℕ}
  {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {z₀ : FlatTorus 2} {Q : B → Matrix (Fin m) (Fin m) ℂ}
  {f : B → FlatTorus 2} {θ : B → FlatTorus 1} {β : ι → Circle → B} {φ : ι → B → Circle}
  {s : B → Fin m → ℂ} {x₀ : B}

/-- The zero of the section does not lie on the circles. -/
theorem IsCircleSystem.notMem_range (hβ : IsCircleSystem I θ β φ) (h0 : θ x₀ = 0) (k : ι) :
    x₀ ∉ range (β k) := fun h => by
  have h1 := (hβ.eq_half_iff x₀).2 ⟨k, h⟩
  rw [h0, ← proj_zero, proj_eq_proj_iff] at h1
  obtain ⟨n, hn⟩ := h1 0
  simp only [PiLp.single_apply, if_true, PiLp.zero_apply] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- **The restricted line is dual to a curve.** -/
theorem IsCircleSystem.exists_isLineOf (hβ : IsCircleSystem I θ β φ) (hs : IsSimpleZero I Q s x₀)
    (h0 : θ x₀ = 0) (hf : ∀ x, f x = secondCircle (θ x)) (hQ : IsLineField I Q)
    (hg : IsLineOf (𝓡 2) {z₀} g) : ∃ (P : B × FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (R : B × FlatTorus 1 → Matrix (Fin (m * 2)) (Fin 2) ℂ),
      IsLineOf (I.prod (𝓡 1)) {p | p.1 = x₀ ∨ (∃ k, p.1 ∈ range (β k)) ∧ p.2 0 = z₀ 0} P ∧
        (∀ a b, ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p => R p a b) ∧
          ∀ p, MapsLine (R p) (P p) (slicedLine g Q f (z₀ 1 - (1 / 2 : ℝ)) p) := by
  set t : AddCircle (1 : ℝ) := z₀ 1 - (1 / 2 : ℝ)
  let h (p : B × FlatTorus 1) : FlatTorus 2 := torusPoint p.2 t + secondCircle (θ p.1)
  have hJ := isLocalDiffeomorph_torusPoint_add t
  have h1 : ContMDiff (I.prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ fun p : B × FlatTorus 1 =>
    (p.2, θ p.1) := contMDiff_snd.prodMk (hβ.contMDiff.comp contMDiff_fst)
  have h2 : ContMDiff (I.prod (𝓡 1)) (𝓡 2) ∞ h := hJ.contMDiff.comp h1
  have h3 (p : B × FlatTorus 1) : h p = z₀ ↔ (∃ k, p.1 ∈ range (β k)) ∧ p.2 0 = z₀ 0 := by
    have h4 : h p = z₀ ↔ p.2 0 + 0 = z₀ 0 ∧ t + θ p.1 0 = z₀ 1 :=
      funext_iff.trans Fin.forall_fin_two
    have h5 : t + θ p.1 0 = z₀ 1 ↔ θ p.1 = proj (.single 0 (1 / 2)) := by
      have h5 : proj (.single 0 (1 / 2)) (0 : Fin 1) = (1 / 2 : ℝ) := by simp [proj]
      rw [← eq_sub_iff_add_eq', sub_sub_cancel, ← h5]
      exact ⟨fun h => funext fun i => Subsingleton.elim 0 i ▸ h, fun h => congrFun h 0⟩
    rw [h4, h5, add_zero, and_comm, hβ.eq_half_iff]
  have h4 (p : B × FlatTorus 1) (hp : h p = z₀) :
      Surjective (mfderiv (I.prod (𝓡 1)) (𝓡 2) h p) := by
    obtain ⟨k, ζ, hζ⟩ := ((h3 p).1 hp).1
    have h5 := hβ.surjective_mfderiv k ζ
    rw [hζ] at h5
    have h6 := (hβ.contMDiff.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I' := 𝓡 1) p)
    have h7 := (hasMFDerivAt_snd (I := I) (I' := 𝓡 1) p).prodMk h6
    have h8 : HasMFDerivAt (I.prod (𝓡 1)) (𝓡 2) h p _ :=
      ((hJ (p.2, θ p.1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h7
    have h9 : Surjective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2)
        (fun q : FlatTorus 1 × FlatTorus 1 => torusPoint q.1 t + secondCircle q.2)
        (p.2, θ p.1)) :=
      ((hJ (p.2, θ p.1)).mfderivToContinuousLinearEquiv (by simp)).surjective
    rw [h8.mfderiv]
    refine h9.comp fun v => ?_
    obtain ⟨w, hw⟩ := h5 v.2
    exact ⟨(w, v.1), Prod.ext rfl hw⟩
  have hL : IsLineOf (I.prod (𝓡 1)) {p | (∃ k, p.1 ∈ range (β k)) ∧ p.2 0 = z₀ 0}
    fun p => g (h p) := (ext h3 : h ⁻¹' {z₀} = _) ▸ hg.comp h2 fun p hp => h4 p hp
  obtain ⟨a, ha, hsa⟩ := hs.exists_surjective
  have h5 (b : Fin m) : ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : B × FlatTorus 1 => s p.1 b :=
    (hs.contMDiff b).comp contMDiff_fst
  have hQ' := hQ.comp (contMDiff_fst (I := I) (J := 𝓡 1) (N := FlatTorus 1))
  have h6 (p : B × FlatTorus 1) : Q p.1 *ᵥ (fun b => Q p.1 b a) = fun b => Q p.1 b a := by
    obtain ⟨t, ht⟩ := hQ.exists_projectsOnto p.1
    exact ht.mulVec_eq_iff.2 ⟨conj (t a), fun b => (ht.apply_eq b a).trans (mul_comm _ _)⟩
  have h7 (p : B × FlatTorus 1) (hp : s p.1 = 0) :
      Surjective (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p : B × FlatTorus 1 => s p.1 a) p) := by
    have h8 : HasMFDerivAt (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p : B × FlatTorus 1 => s p.1 a) p _ :=
      ((hs.contMDiff a).mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_fst (I' := 𝓡 1) p)
    rw [h8.mfderiv, (hs.eq_zero_iff p.1).1 hp]
    exact hsa.comp fun v => ⟨(v, 0), rfl⟩
  obtain ⟨P, R, hP, hR, hR'⟩ := hQ'.exists_isLineOf_tensor h5 (fun b => hQ'.contMDiff b a)
    (fun p => hs.mulVec_eq p.1) h6
    (fun p hp hp' => ha ((hs.eq_zero_iff p.1).1 hp ▸ congrFun hp' a))
    (fun p hp => ⟨a, ((hs.eq_zero_iff p.1).1 hp).symm ▸ ha, h7 p hp⟩) hL
    fun p ⟨⟨k, hk⟩, _⟩ hp => hβ.notMem_range h0 k ((hs.eq_zero_iff p.1).1 hp ▸ hk)
  refine ⟨P, R, ?_, hR, fun p => ?_⟩
  · convert hP using 1
    exact ext fun p => or_congr_left (hs.eq_zero_iff p.1).symm
  · rw [slicedLine, hf]
    exact hR' p

end FurtherProofs.InstantonKnot
