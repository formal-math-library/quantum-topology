/-
Planes in a page, swept by the turn of the pages.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SmoothTurn

/-!
# Planes in a page

An embedded plane in the page of angle `π / 2` of an open book is swept by the turn of the pages
through a plane times an open interval.  So an isotopy of the plane with compact support extends to
an isotopy of the manifold that is constant along the turn over the upper half.

## Main definitions

* `FurtherProofs.ContactClass.IsPagePlane L π G`: the plane `G` in the page.
* `FurtherProofs.ContactClass.turnBox H G`: the plane swept by the turn.

## Main results

* `FurtherProofs.ContactClass.IsPagePlane.isLocalDiffeomorph_turnBox`: the sweep is a chart.
* `FurtherProofs.ContactClass.IsPagePlane.exists_isotopy`: isotopies of the plane extend.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The map `G` embeds the plane in the page of angle `π / 2` of an open book. -/
structure IsPagePlane (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (G : ℂ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ G
  injective_mfderiv : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z)
  injective : Injective G
  mem_page : ∀ z, G z ∉ (⋃ i, range (L i)) ∧ π (G z) = Complex.I

/-- The plane `G`, swept by the turn `H` through less than a half turn to either side. -/
def turnBox (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (G : ℂ → M) (p : ℝ × ℂ) : M :=
  H (2 * Real.arctan p.1) (G p.2)

private theorem arg_exp_arctan (t : ℝ) :
    (Circle.exp (2 * Real.arctan t) : ℂ).arg = 2 * Real.arctan t :=
  Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan t])
    (by linarith [Real.arctan_lt_pi_div_two t])

namespace IsPagePlane

variable {G : ℂ → M} (hG : IsPagePlane L π G) (h : IsSmoothTurn π T H)
include hG

/-- The plane in other linear coordinates. -/
theorem comp_equiv (e : ℂ ≃L[ℝ] ℂ) : IsPagePlane L π (G ∘ e) := by
  refine ⟨hG.contMDiff.comp e.contDiff.contMDiff, fun z => ?_, hG.injective.comp e.injective,
    fun z => hG.mem_page _⟩
  rw [mfderiv_comp z (hG.contMDiff.mdifferentiableAt (by simp))
    (e.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv, e.fderiv]
  exact (hG.injective_mfderiv _).comp e.injective

include h

/-- The angle does not change along the plane. -/
theorem mfderiv_angle_mfderiv (z w : ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (G z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z w) = 0 := by
  refine (mfderiv_comp_apply z ((h.angle _ (hG.mem_page z).1).1.mdifferentiableAt (by simp))
    (hG.contMDiff.mdifferentiableAt (by simp)) w).symm.trans ?_
  rw [show π ∘ G = fun _ => Complex.I from funext fun z => (hG.mem_page z).2, mfderiv_const]
  rfl

/-- The directions in which the angle does not change are tangent to the plane. -/
theorem exists_mfderiv_eq {z : ℂ} {v : TangentSpace (𝓡 3) (G z)}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (G z) v = 0) : ∃ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z w = v := by
  let A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z).toLinearMap
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (G z)).toLinearMap
  have h1 : LinearMap.ker B ≠ ⊤ := fun h0 => (h.angle _ (hG.mem_page z).1).2.2
    (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h0))
  have h2 := Submodule.finrank_lt h1
  have h3 : LinearMap.range A = LinearMap.ker B := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact hG.mfderiv_angle_mfderiv h z w
    · rw [LinearMap.finrank_range_of_inj (f := A) (hG.injective_mfderiv z),
        Complex.finrank_real_complex]
      rw [finrank_euclideanSpace_fin] at h2
      omega
  exact h3.ge hv

/-- The angle on the swept plane. -/
theorem angle_turnBox (p : ℝ × ℂ) :
    π (turnBox H G p) = Circle.exp (2 * Real.arctan p.1) * Complex.I := by
  rw [turnBox, h.angle_turn _ (hG.mem_page _).1, (hG.mem_page _).2]

/-- The sweep is injective. -/
theorem injective_turnBox : Injective (turnBox H G) := fun p q e => by
  have h1 := hG.angle_turnBox h p
  rw [e, hG.angle_turnBox h q] at h1
  have h2 := arg_exp_arctan p.1
  rw [← mul_right_cancel₀ Complex.I_ne_zero h1, arg_exp_arctan] at h2
  refine Prod.ext (Real.arctan_injective (by linarith)) (hG.injective ?_)
  rw [turnBox, turnBox, h2] at e
  exact (H _).injective e

/-- A turned point of the page is swept only if it is in the plane. -/
theorem eq_of_turnBox_eq {x : M} (hx : x ∉ ⋃ i, range (L i)) (hπ : π x = Complex.I) {s : ℝ}
    (hs : |s| < Real.pi) {p : ℝ × ℂ} (hp : turnBox H G p = H s x) : G p.2 = x := by
  have h1 : (Circle.exp (2 * Real.arctan p.1) : ℂ) = Circle.exp s :=
    mul_right_cancel₀ Complex.I_ne_zero <| by
      rw [← hG.angle_turnBox h, hp, h.angle_turn _ hx, hπ]
  have h2 := arg_exp_arctan p.1
  rw [h1, Circle.arg_exp (abs_lt.1 hs).1 (abs_lt.1 hs).2.le] at h2
  rw [turnBox, ← h2] at hp
  exact (H s).injective hp

/-- The swept plane meets the page in the plane. -/
theorem turnBox_eq {p : ℝ × ℂ} (hp : π (turnBox H G p) = Complex.I) : turnBox H G p = G p.2 :=
  (hG.eq_of_turnBox_eq h (h.turn_notMem _ (hG.mem_page _).1) hp (by simp [Real.pi_pos])
    (h.turn_zero _).symm).symm

/-- **The sweep is a chart** of the manifold. -/
theorem isLocalDiffeomorph_turnBox [IsManifold (𝓡 3) ∞ M] :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (turnBox H G) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => 2 * Real.arctan p.1 :=
    contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst)
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (turnBox H G) :=
    h.contMDiff.comp (ha.contMDiff.prodMk (hG.contMDiff.comp contDiff_snd.contMDiff))
  intro p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hs _) ?_
  set D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnBox H G) p
  suffices hinj : Injective D from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hsp := hs.mdifferentiableAt (x := p) (by simp)
  -- the time
  have hw1 : w.1 = 0 := by
    have h1 := mfderiv_comp_apply p ((h.angle _ (h.turn_notMem _ (hG.mem_page p.2).1)).1
      |>.mdifferentiableAt (by simp)) hsp w
    have h2 := (((((Real.hasDerivAt_arctan p.1).const_mul 2).ofReal_comp.mul_const Complex.I).cexp
      |>.mul_const Complex.I).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (F := ℂ)))
    rw [show π ∘ turnBox H G = (fun t : ℝ =>
      Complex.exp (((2 * Real.arctan t : ℝ) : ℂ) * Complex.I) * Complex.I) ∘ Prod.fst from
        funext (hG.angle_turnBox h), mfderiv_eq_fderiv, h2.fderiv] at h1
    have h3 := h1.trans ((congrArg _ hw).trans (map_zero _))
    have h4 := Complex.exp_ne_zero (((2 * Real.arctan p.1 : ℝ) : ℂ) * Complex.I)
    have h5 : (w.1 : ℂ) * (Complex.exp (((2 * Real.arctan p.1 : ℝ) : ℂ) * Complex.I) *
        (((2 * (1 / (1 + p.1 ^ 2)) : ℝ) : ℂ) * Complex.I) * Complex.I) = 0 := h3
    have h6 : ((2 * (1 / (1 + p.1 ^ 2)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (mul_ne_zero
      (mul_ne_zero h4 (mul_ne_zero h6 Complex.I_ne_zero)) Complex.I_ne_zero))
  -- the plane
  refine Prod.ext hw1 ((injective_iff_map_eq_zero _).1 (hG.injective_mfderiv p.2) w.2 ?_)
  have h1 := mfderiv_comp_apply (f := fun z : ℂ => (p.1, z)) p.2
    (show MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnBox H G) (p.1, p.2) from hsp)
    (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt.mdifferentiableAt w.2
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z : ℂ => (p.1, z)) p.2 w.2 = w := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right p.1 p.2).fderiv]
    exact Prod.ext hw1.symm rfl
  rw [h2, show turnBox H G ∘ (fun z : ℂ => (p.1, z)) = H (2 * Real.arctan p.1) ∘ G from rfl] at h1
  have h3 := mfderiv_comp_apply p.2 ((H (2 * Real.arctan p.1)).contMDiff.mdifferentiableAt
    (x := G p.2) (by simp)) (hG.contMDiff.mdifferentiableAt (by simp)) w.2
  exact (injective_iff_map_eq_zero _).1
    ((H (2 * Real.arctan p.1)).isLocalDiffeomorph (G p.2) |>.mfderivToContinuousLinearEquiv
      (by simp)).injective _ (h3.symm.trans (h1.trans hw))

/-- The sweep is an open embedding. -/
theorem isOpenEmbedding_turnBox [IsManifold (𝓡 3) ∞ M] :
    Topology.IsOpenEmbedding (turnBox H G) :=
  .of_continuous_injective_isOpenMap (hG.isLocalDiffeomorph_turnBox h).contMDiff.continuous
    (hG.injective_turnBox h) (hG.isLocalDiffeomorph_turnBox h).isLocalHomeomorph.isOpenMap

omit hG h in
/-- The coordinates of the points over a closed interval of times. -/
theorem turnBox_tan {b s : ℝ} (hs : |s| ≤ 2 * Real.arctan b) (z : ℂ) :
    turnBox H G (Real.tan (s / 2), z) = H s (G z) ∧ Real.tan (s / 2) ∈ Icc (-b) b := by
  have hb := Real.arctan_lt_pi_div_two b
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have h3 : Real.arctan (Real.tan (s / 2)) = s / 2 :=
    Real.arctan_tan (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [turnBox, h3, mul_div_cancel₀ _ two_ne_zero]
  · rw [← Real.arctan_strictMono.le_iff_le, Real.arctan_neg, h3]
    linarith
  · rw [← Real.arctan_strictMono.le_iff_le, h3]
    linarith

/-- **An isotopy of the plane extends** to an isotopy that is constant along the turn over the upper
half.  It fixes a closed set that the plane does not meet there, and it keeps the lower half. -/
theorem exists_isotopy [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Set M} (hK : IsClosed K)
    (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K) {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily univ Θ) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Ψ ∧
      (∀ t, ∀ x ∈ K, Ψ t x = x) ∧
      (∀ z s, |s| ≤ Real.pi / 2 → Ψ 1 (H s (G z)) = H s (G (Θ 1 z))) ∧
      ∀ x, (Ψ 1 x ∉ (⋃ i, range (L i)) ∧ (π (Ψ 1 x)).im < 0) ↔
        (x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0) := by
  have ho := hG.isOpenEmbedding_turnBox h
  have hd := hG.isLocalDiffeomorph_turnBox h
  obtain ⟨h1, h2, h3, C, hC, -, hid⟩ := hΘ
  -- the times near the upper half at which the support misses the closed set
  obtain ⟨u, v, hu, -, hu1, hCv, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hC (hK.isOpen_compl.preimage ho.continuous)
    fun p hp => by
      have h4 := Real.arctan_strictMono.monotone hp.1.1
      have h5 := Real.arctan_strictMono.monotone hp.1.2
      rw [Real.arctan_neg, Real.arctan_one] at h4
      rw [Real.arctan_one] at h5
      exact hGK p.2 _ (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨β, hβ, -, hβ1, B, hB, hBu, hβ0⟩ :=
    Manifold.exists_contDiff_eq_one_near isCompact_Icc hu hu1
  have hΞ := Manifold.IsSupportedFamily.fibre_snd (U := v) ⟨h1, h2, h3, C, hC, hCv, hid⟩ hβ hB hBu
    hβ0
  obtain ⟨D, hD, hDuv, hDid⟩ := hΞ.2.2.2
  have : Nonempty M := ⟨G 0⟩
  obtain ⟨Ψ, hΨ, hΨG, hΨ0, hΨD⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) ho
    hd.contMDiff (fun p => ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun t (p : ℝ × ℂ) => (p.1, Θ (t * β p.1) p.2))
    (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hΞ.1.contMDiff) hΞ.bijective
    (fun t p => by rw [mfderiv_eq_fderiv]; exact hΞ.bijective_fderiv t p) hD hDid
  refine ⟨Ψ, ⟨hΨ, Diffeomorph.ext (hΨ0 0 (funext hΞ.2.1)), _, hD.image ho.continuous, hΨD⟩,
    fun t x hx => hΨD t x ?_, fun z s hs => ?_, fun x => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact huv (hDuv hp) hx
  · have hs1 : |s| ≤ 2 * Real.arctan 1 := by
      rw [Real.arctan_one]
      linarith
    obtain ⟨h4, h5⟩ := turnBox_tan (H := H) (G := G) hs1 z
    rw [← h4, hΨG, hβ1.self_of_nhdsSet _ h5, one_mul, (turnBox_tan hs1 _).1]
  · by_cases hx : x ∈ range (turnBox H G)
    · obtain ⟨p, rfl⟩ := hx
      rw [hΨG, hG.angle_turnBox h, hG.angle_turnBox h]
      exact and_congr_left fun _ => iff_of_true (h.turn_notMem _ (hG.mem_page _).1)
        (h.turn_notMem _ (hG.mem_page _).1)
    · rw [hΨD 1 x fun hm => hx (image_subset_range _ _ hm)]

end IsPagePlane

end FurtherProofs.ContactClass

end
