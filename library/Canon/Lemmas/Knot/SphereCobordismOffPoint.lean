/-
A knot cobordism in the 3-sphere times the interval as a link cobordism in Euclidean 3-space.
-/
import Canon.Knot.SphereCobordism
import Canon.Lemmas.Knot.SphereCobordismHeight
import Canon.Knot.Sphere
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.StereographicEquivalence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Knot cobordisms in the 3-sphere miss a point

The projection of the surface of a knot cobordism in `S³ × ℝ` to the sphere is covered by the
images of finitely many smooth maps of the plane, so it misses a point.  After a rotation the
cobordism avoids the line over the pole of the stereographic projection and becomes a link
cobordism in `ℝ³ × ℝ` with the same heights.  In the convention of link cobordisms the pair
(velocity, upward vector) is positive, so the two forms of the orientation are exchanged.

## Main results

* `Knot.SphereCobordism.exists_notMem_projection`: a point of the sphere under no point of the
  cobordism.
* `Knot.SphereCobordism.exists_linkCobordism`: the link cobordism in `ℝ³ × ℝ`, with a
  homeomorphic surface, a Morse height if the cobordism has one, no critical point if the
  cobordism has none, and as many maxima.
-/

open scoped Manifold ContDiff Topology EuclideanSpace
open Metric Set Filter Module

noncomputable section

namespace Knot

/-- The velocity of a component of a link of a normed space is periodic. -/
theorem Link.periodic_deriv_component {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Link 𝓘(ℝ, F) F n) (i : Fin n) : Function.Periodic (deriv (L i)) (2 * Real.pi) := fun x => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f x) (funext (L.periodic i))

/-- Some function of the points gives the velocity at every parameter of a knot. -/
theorem Link.exists_velocity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Link 𝓘(ℝ, F) F 1) : ∃ v : F → F, ∀ s, v (k 0 s) = deriv (k 0) s := by
  refine ⟨Function.extend (k 0) (deriv (k 0)) 0, fun s => ?_⟩
  have h : Function.FactorsThrough (deriv (k 0)) (k 0) := fun a b hab => by
    obtain ⟨-, m, hm⟩ := k.injective hab
    rw [show a = b + m * (2 * Real.pi) by linarith]
    exact (k.periodic_deriv_component 0).int_mul m b
  exact h.extend_apply _ s

namespace IsPositiveChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c c₁ c₂ : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V W : Set (ℝ × ℝ)} {φ χ : ℝ × ℝ → E}

/-- If a parametrization is positive for two pairs of forms, every parametrization through one
of its points which is positive for one of the pairs is positive there for the other. -/
theorem wedge_pos_of_common (hφ : IsPositiveChart S c₁ V φ) (h₁ : IsPositiveChart S c₁ W χ)
    (h₂ : IsPositiveChart S c₂ W χ) {q r : ℝ × ℝ} (hq : q ∈ V) (hr : r ∈ W) (hqr : φ q = χ r) :
    0 < wedge (c₂ (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  obtain ⟨a, b, c', d, hdet, e1, e2⟩ := hφ.exists_fderiv_eq h₁ hq hr hqr
  have h := h₂.wedge_pos hr
  rw [e1, e2, hqr]
  have e : wedge (c₂ (χ r)) (a • fderiv ℝ χ r (1, 0) + c' • fderiv ℝ χ r (0, 1))
      (b • fderiv ℝ χ r (1, 0) + d • fderiv ℝ χ r (0, 1)) =
      (a * d - b * c') * wedge (c₂ (χ r)) (fderiv ℝ χ r (1, 0)) (fderiv ℝ χ r (0, 1)) := by
    simp only [wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos hdet h

end IsPositiveChart

/-- The second derivative of a function read after exchanging the parameters is injective only if
that of the function is. -/
theorem injective_fderiv_fderiv_of_comp_swap {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ g) q)
    (h : Function.Injective (fderiv ℝ (fderiv ℝ fun x => g x.swap) q.swap)) :
    Function.Injective (fderiv ℝ (fderiv ℝ g) q) := by
  obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, ∀ x, L x = x.swap :=
    ⟨ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, fun _ => rfl⟩
  let P : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
  have h1 : fderiv ℝ (fun x => g x.swap) = fun x => P (fderiv ℝ g (L x)) := funext fun x => by
    have e : (fun x => g x.swap) = g ∘ L := funext fun y => by simp [hL]
    rw [e, L.comp_right_fderiv]
    rfl
  have h2 : fderiv ℝ (fun x => P (fderiv ℝ g (L x))) q.swap =
      P.comp ((fderiv ℝ (fderiv ℝ g) q).comp (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) := by
    have hd' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) (L q.swap) := by
      rw [hL, Prod.swap_swap]
      exact hd.hasFDerivAt
    exact (P.hasFDerivAt.comp q.swap (hd'.comp q.swap L.hasFDerivAt)).fderiv
  intro v w hvw
  rw [h1, h2] at h
  have := @h (L.symm v) (L.symm w) (by simp [hvw])
  exact L.symm.injective this

namespace SphereCobordism

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A knot cobordism misses a point of the sphere.**  Arbitrarily near any point of the sphere
there is a point which is the projection of no point of the cobordism. -/
theorem exists_notMem_projection (C : SphereCobordism K K') {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 ∧ dist p x < δ ∧ ∀ z ∈ C.carrier, z.1 ≠ p := by
  classical
  obtain ⟨L, -⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ, ∀ u, L u = (u 0, u 1) :=
    ⟨(EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ), fun _ => rfl⟩
  -- a piece with a parametrization by the whole plane around every point
  have hpiece : ∀ z ∈ C.carrier, ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
      (U : Set (EuclideanSpace ℝ (Fin 4) × ℝ)), ContDiff ℝ 1 G ∧ IsOpen U ∧ z ∈ U ∧
        ∀ w ∈ C.carrier ∩ U, w.1 ∈ range G := by
    intro z hz
    obtain ⟨V, φ, hφ, q, hq, hqz⟩ := C.exists_chart' z hz
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hφ.isOpen.preimage L.continuous) (L.symm q)
      (by simpa using hq)
    have hB : IsOpen (L '' ball (L.symm q) r) := L.toHomeomorph.isOpenMap _ isOpen_ball
    have hBV : L '' ball (L.symm q) r ⊆ V := image_subset_iff.2 hrV
    obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hBV hB
    let e := OpenPartialHomeomorph.univBall (L.symm q) r
    have he : ∀ u, e u ∈ ball (L.symm q) r := fun u =>
      OpenPartialHomeomorph.univBall_target (L.symm q) hr ▸ e.map_source
        ((OpenPartialHomeomorph.univBall_source (L.symm q) r).symm ▸ mem_univ u)
    refine ⟨fun u => (φ (L (e u))).1, U, ?_, hU, ?_, fun w hw => ?_⟩
    · have h1 : ContDiffOn ℝ 1 (fun y => (φ y).1) V :=
        (hφ.contDiffOn.of_le (by exact_mod_cast le_top)).fst
      exact h1.comp_contDiff (L.contDiff.comp OpenPartialHomeomorph.contDiff_univBall)
        fun u => hrV (he u)
    · have h1 : φ q ∈ φ '' (L '' ball (L.symm q) r) :=
        ⟨q, ⟨L.symm q, mem_ball_self hr, by simp⟩, rfl⟩
      rw [hUeq, hqz] at h1
      exact h1.2
    · rw [← hUeq] at hw
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
      refine ⟨e.symm y, ?_⟩
      show (φ (L (e (e.symm y)))).1 = _
      rw [e.right_inv ((OpenPartialHomeomorph.univBall_target (L.symm q) hr).symm ▸ hy)]
  choose G U hG hU hzU hGU using hpiece
  obtain ⟨T, hT⟩ := C.isCompact'.elim_finite_subcover
    (fun z : ↥(C.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) => U z.1 z.2.1) (fun z => hU _ _)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU z hz.1⟩
  obtain ⟨p, hp, hpx, hpG⟩ := GeneralPosition.exists_mem_sphere_notMem_range
    (G := fun z : T => G z.1.1 z.1.2.1) (fun z => hG _ _) (by simp) hx hδ
  refine ⟨p, hp, hpx, fun z hz => ?_⟩
  -- a point over every point of the carrier lies between the two ends
  obtain ⟨t, hzt, ht⟩ : ∃ t, (z.1, t) ∈ C.carrier ∧ t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ε₀, hε₀, hb⟩ := C.bottom'
    obtain ⟨ε₁, hε₁, htp⟩ := C.top'
    rcases lt_or_ge z.2 0 with h0 | h0
    · exact ⟨0, ((hb 0 hε₀).1 z.1).2 (((hb z.2 (by linarith)).1 z.1).1 hz), le_rfl, zero_le_one⟩
    rcases le_or_gt z.2 1 with h1 | h1
    · exact ⟨z.2, hz, h0, h1⟩
    · exact ⟨1, ((htp 1 (by linarith)).1 z.1).2 (((htp z.2 (by linarith)).1 z.1).1 hz),
        zero_le_one, le_rfl⟩
  obtain ⟨y, hy⟩ := mem_iUnion₂.1 (hT (show (z.1, t) ∈ C.carrier ∩ _ from ⟨hzt, ht⟩))
  intro hzp
  exact hpG ⟨y, hy.1⟩ (hzp ▸ hGU _ _ (z.1, t) ⟨hzt, hy.2⟩)

/-- **A knot cobordism in the 3-sphere as a link cobordism in `ℝ³`.**  A knot cobordism from `K`
to `K'` gives knots of `ℝ³` with isotopic images and a link cobordism between them with a
homeomorphic surface, on which the height is Morse if it is on the given one, has no critical
point if it has none there, and which has as many interior local maxima of the height. -/
theorem exists_linkCobordism (C : SphereCobordism K K') :
    ∃ (k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (S : LinkCobordism k k'), K.IsotopicB k.toSphere ∧ K'.IsotopicB k'.toSphere ∧
      Nonempty (S.surface ≃ₜ C.surface) ∧
      (C.IsMorse → ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
        fderiv ℝ (fun r => (φ r).2) q = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q)) ∧
      ((∀ V φ, IsPositiveChart C.carrier C.coframe V φ → ∀ q ∈ V,
          fderiv ℝ (fun r => (φ r).2) q ≠ 0) →
        ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
          fderiv ℝ (fun r => (φ r).2) q ≠ 0) ∧
      {p | p ∈ S.carrier ∧ 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMaxOn Prod.snd S.carrier p}.encard =
        C.maxima.encard := by
  classical
  -- a rotation taking a missed point to the pole
  obtain ⟨p, hp1, hpN, hp⟩ := C.exists_notMem_projection
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  obtain ⟨Rp, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := p) (by simp) hp1 hpN'
  obtain ⟨R, hR⟩ : ∃ R, R = Rp 1 := ⟨_, rfl⟩
  rw [← hR] at hR1
  -- the two maps
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ,
      Φ = fun z => (R.symm (stereoInv z.1 : EuclideanSpace ℝ (Fin 4)), z.2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      Q = fun z => (stereoProj (R z.1), z.2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Set (EuclideanSpace ℝ (Fin 4) × ℝ),
      W = {z | R z.1 3 ≠ 1} := ⟨_, rfl⟩
  have hWo : IsOpen W := by
    rw [hW]
    exact isOpen_ne_fun (((EuclideanSpace.proj (3 : Fin 4)).continuous.comp R.continuous).comp
      continuous_fst) continuous_const
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [hΦ]
    exact ((R.symm.toContinuousLinearEquiv.contDiff.comp contDiff_coe_stereoInv).comp
      contDiff_fst).prodMk contDiff_snd
  have hQs : ContDiffOn ℝ ∞ Q W := by
    rw [hQ, hW]
    exact (contDiffOn_stereoProj.comp ((R.toContinuousLinearEquiv.contDiff.comp
      contDiff_fst).contDiffOn) fun z hz => hz).prodMk contDiff_snd.contDiffOn
  have hQΦ : ∀ z, Q (Φ z) = z := fun z => by simp [hQ, hΦ, stereoProj_stereoInv]
  have hΦW : ∀ z, Φ z ∈ W := fun z => by
    rw [hW, hΦ]
    simpa using stereoInv_apply_three_ne_one z.1
  have hΦinj : Function.Injective Φ := Function.LeftInverse.injective hQΦ
  have hsnd : ∀ z, (Φ z).2 = z.2 := fun z => by simp [hΦ]
  have hCW : ∀ z ∈ C.carrier, z ∈ W ∧ Φ (Q z) = z := by
    intro z hz
    have hn : ‖R z.1‖ = 1 := by rw [R.norm_map]; exact C.norm_eq_one' z hz
    have h3 : R z.1 3 ≠ 1 := by
      refine apply_three_ne_one_of_ne_spherePole
        (y := ⟨R z.1, mem_sphere_zero_iff_norm.2 hn⟩) fun he => ?_
      exact hp z hz (R.injective ((congrArg Subtype.val he).trans hR1.symm))
    refine ⟨by rw [hW]; exact h3, ?_⟩
    rw [hΦ, hQ]
    simp only
    rw [stereoInv_stereoProj hn h3, R.symm_apply_apply]
  -- the two knots
  have hσ := contMDiffOn_stereoProj_coe
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  have hσinj : InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy]
    exact congrArg stereoInv hxy
  have hσd := Link.injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv hσ hισ
  have hknot : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ),
      (∀ s, ((L 0 s : EuclideanSpace ℝ (Fin 4)), t) ∈ C.carrier) →
      ∃ l : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        L.IsotopicB l.toSphere ∧ ∀ s τ, Φ (l 0 s, τ) = ((L 0 s : EuclideanSpace ℝ (Fin 4)), τ) := by
    intro L t hL
    have hmiss : ∀ i s, L.rotate R i s ≠ spherePole := fun i s h => by
      rw [Subsingleton.elim i 0] at h
      have h' : R (L 0 s : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) :=
        congrArg Subtype.val h
      exact hp _ (hL s) (R.injective (h'.trans hR1.symm))
    obtain ⟨l, -, hl⟩ := Link.exists_isSmoothFamily_comp hσ hσinj hσd
      (Link.isSmoothFamily_const (L.rotate R)) fun _ => hmiss
    refine ⟨l 0, ?_, fun s τ => ?_⟩
    · have h2 : L.rotate R = (l 0).toSphere := by
        ext i s
        rw [Link.toSphere_apply, hl, hισ _ (hmiss i s)]
      rw [← h2, hR]
      exact L.isotopic_rotate_of_path hR0 hRs
    · rw [hΦ]
      simp only
      rw [hl, hισ _ (hmiss 0 s)]
      exact congrArg (fun v => (v, τ)) (R.symm_apply_apply _)
  obtain ⟨ε₀, hε₀, hb⟩ := C.bottom'
  obtain ⟨ε₁, hε₁, htp⟩ := C.top'
  have hmem : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (s : ℝ),
      (L 0 s : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' L.carrier := fun L s =>
    ⟨_, mem_iUnion.2 ⟨0, s, rfl⟩, rfl⟩
  obtain ⟨k, hKk, hk⟩ := hknot K 0 fun s => ((hb 0 hε₀).1 _).2 (hmem K s)
  obtain ⟨k', hKk', hk'⟩ := hknot K' 1 fun s => ((htp 1 (by linarith)).1 _).2 (hmem K' s)
  -- the pair of forms, exchanged and patched at the two ends
  obtain ⟨raw, hraw⟩ : ∃ raw : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ),
      raw = fun z => ((C.coframe (Φ z)).2.comp (fderiv ℝ Φ z),
        (C.coframe (Φ z)).1.comp (fderiv ℝ Φ z)) := ⟨_, rfl⟩
  have hrawv : ∀ z u w, wedge (raw z) u w =
      wedge (C.coframe (Φ z)) (fderiv ℝ Φ z w) (fderiv ℝ Φ z u) := by
    intro z u w
    simp only [hraw, wedge, ContinuousLinearMap.comp_apply]
    ring
  obtain ⟨v, hv⟩ := k.exists_velocity
  obtain ⟨v', hv'⟩ := k'.exists_velocity
  obtain ⟨a, ha, ha', ha''⟩ : ∃ a : ℝ, 0 < a ∧ a < ε₀ ∧ a < 1 / 2 :=
    ⟨min ε₀ (1 / 2) / 2, by positivity,
      by linarith [min_le_left ε₀ (1 / 2 : ℝ)], by linarith [min_le_right ε₀ (1 / 2 : ℝ)]⟩
  obtain ⟨b, hb0, hb', hb''⟩ : ∃ b : ℝ, 0 < b ∧ b < ε₁ ∧ b < 1 / 2 :=
    ⟨min ε₁ (1 / 2) / 2, by positivity,
      by linarith [min_le_left ε₁ (1 / 2 : ℝ)], by linarith [min_le_right ε₁ (1 / 2 : ℝ)]⟩
  obtain ⟨co, hco⟩ : ∃ co : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ),
      co = fun z => if z.2 < a then collarCoframe (v z.1)
        else if 1 - b < z.2 then collarCoframe (v' z.1) else raw z := ⟨_, rfl⟩
  -- over an end the surface is a cylinder with charts positive for both pairs
  have hcyl : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (l : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (J : Set ℝ),
      (∀ s τ, Φ (l 0 s, τ) = ((L 0 s : EuclideanSpace ℝ (Fin 4)), τ)) → IsOpen J →
      (∀ t ∈ J, (∀ x, (x, t) ∈ C.carrier ↔ x ∈ Subtype.val '' L.carrier) ∧
        ∀ s, 0 < wedge (C.coframe ((L 0 s : EuclideanSpace ℝ (Fin 4)), t)) (0, 1)
          (deriv (fun r => (L 0 r : EuclideanSpace ℝ (Fin 4))) s, 0)) →
      (∀ t ∈ J, ∀ s, co (l 0 s, t) = raw (l 0 s, t) ∨
        co (l 0 s, t) = collarCoframe (deriv (l 0) s)) →
      (∀ t ∈ J, ∀ x, (x, t) ∈ Φ ⁻¹' C.carrier ↔ x ∈ l.carrier) ∧
      ∀ z ∈ Φ ⁻¹' C.carrier, z.2 ∈ J → ∃ V φ, IsPositiveChart (Φ ⁻¹' C.carrier) raw V φ ∧
        IsPositiveChart (Φ ⁻¹' C.carrier) co V φ ∧ z ∈ φ '' V := by
    intro L l J hl hJ hend hcases
    have hslice : ∀ t ∈ J, ∀ x, (x, t) ∈ Φ ⁻¹' C.carrier ↔ x ∈ l.carrier := by
      intro t ht x
      constructor
      · intro hx
        have h1 : ((Φ (x, t)).1, t) ∈ C.carrier := by
          have e : ((Φ (x, t)).1, t) = Φ (x, t) := Prod.ext rfl (hsnd (x, t)).symm
          rw [e]
          exact hx
        obtain ⟨y, hy, hy'⟩ := ((hend t ht).1 _).1 h1
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
        refine mem_iUnion.2 ⟨0, s, ?_⟩
        have h2 : Φ (l 0 s, t) = Φ (x, t) := by
          rw [Subsingleton.elim i 0] at hy'
          rw [hl]
          exact Prod.ext hy' (hsnd (x, t)).symm
        exact congrArg Prod.fst (hΦinj h2)
      · intro hx
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
        rw [Subsingleton.elim i 0, mem_preimage, hl]
        exact ((hend t ht).1 _).2 (hmem L s)
    have hposraw : ∀ τ ∈ J, ∀ s, 0 < wedge (raw (l 0 s, τ)) (deriv (l 0) s, 0) (0, 1) := by
      intro τ hτ s
      have hd : DifferentiableAt ℝ Φ (l 0 s, τ) := hΦs.differentiable (by simp) _
      have e1 : fderiv ℝ Φ (l 0 s, τ) (deriv (l 0) s, 0) =
          (deriv (fun r => (L 0 r : EuclideanSpace ℝ (Fin 4))) s, 0) := by
        have h1 : HasDerivAt (fun r => (l 0 r, τ)) (deriv (l 0) s, (0 : ℝ)) s :=
          ((l.contDiff 0).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s τ)
        have h2 := hd.hasFDerivAt.comp_hasDerivAt s h1
        have h3 : (fun r => Φ (l 0 r, τ)) = fun r => ((L 0 r : EuclideanSpace ℝ (Fin 4)), τ) :=
          funext fun r => hl r τ
        have h4 : DifferentiableAt ℝ (fun r => (L 0 r : EuclideanSpace ℝ (Fin 4))) s := by
          have := h2.differentiableAt.fst
          simp only [Function.comp_def, hl] at this
          exact this
        rw [Function.comp_def, h3] at h2
        exact h2.unique (h4.hasDerivAt.prodMk (hasDerivAt_const s τ))
      have e2 : fderiv ℝ Φ (l 0 s, τ) (0, 1) = (0, 1) := by
        have h1 : HasDerivAt (fun r => (l 0 s, r)) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) τ :=
          (hasDerivAt_const τ _).prodMk (hasDerivAt_id τ)
        have h2 := hd.hasFDerivAt.comp_hasDerivAt τ h1
        have h3 : (fun r => Φ (l 0 s, r)) = fun r => ((L 0 s : EuclideanSpace ℝ (Fin 4)), r) :=
          funext fun r => hl s r
        rw [Function.comp_def, h3] at h2
        exact h2.unique ((hasDerivAt_const τ _).prodMk (hasDerivAt_id τ))
      rw [hrawv, e1, e2, hl]
      exact (hend τ hτ).2 s
    have hposco : ∀ τ ∈ J, ∀ s, 0 < wedge (co (l 0 s, τ)) (deriv (l 0) s, 0) (0, 1) := by
      intro τ hτ s
      rcases hcases τ hτ s with h | h <;> rw [h]
      · exact hposraw τ hτ s
      · exact wedge_collarCoframe_pos (l.deriv_ne_zero 0 s)
    refine ⟨hslice, fun z hz hzJ => ?_⟩
    obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 ((hslice z.2 hzJ z.1).1 hz)
    rw [Subsingleton.elim i 0] at hs₀
    have heq : {q : EuclideanSpace ℝ (Fin 3) × ℝ | q.1 ∈ l.carrier} ∩ {q | q.2 ∈ J} =
        Φ ⁻¹' C.carrier ∩ {q | q.2 ∈ J} := by
      ext q
      exact ⟨fun h => ⟨(hslice q.2 h.2 q.1).2 h.1, h.2⟩, fun h => ⟨(hslice q.2 h.2 q.1).1 h.1, h.2⟩⟩
    refine ⟨_, _, (isPositiveChart_cylinderMap l raw 0 hJ s₀ le_rfl hposraw).of_inter_eq
      (hJ.preimage continuous_snd) heq (fun q hq => hq.2) (fun _ _ => rfl),
      (isPositiveChart_cylinderMap l co 0 hJ s₀ le_rfl hposco).of_inter_eq
      (hJ.preimage continuous_snd) heq (fun q hq => hq.2) (fun _ _ => rfl), (s₀, z.2),
      ⟨?_, hzJ⟩, Prod.ext hs₀ rfl⟩
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨hbot, hbchart⟩ := hcyl K k {t | t < ε₀ ∧ t < 1 / 2} hk
    ((isOpen_gt' ε₀).inter (isOpen_gt' (1 / 2))) (fun t ht => hb t ht.1) fun t ht s => by
      by_cases h : t < a
      · right
        simp [hco, h, hv]
      · left
        simp [hco, h, show ¬ 1 - b < t by linarith [ht.2]]
  obtain ⟨htop, htchart⟩ := hcyl K' k' {t | 1 - ε₁ < t ∧ 1 / 2 < t} hk'
    ((isOpen_lt' (1 - ε₁)).inter (isOpen_lt' (1 / 2))) (fun t ht => htp t ht.1) fun t ht s => by
      have h0 : ¬ t < a := by linarith [ht.2]
      by_cases h : 1 - b < t
      · right
        simp [hco, h0, h, hv']
      · left
        simp [hco, h0, h]
  -- the derivative of the inverse projection along a parametrization
  have hpull : ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ},
      IsPositiveChart C.carrier C.coframe V φ →
      IsPositiveChart (Φ ⁻¹' C.carrier) raw (Prod.swap ⁻¹' V) ((Q ∘ φ) ∘ Prod.swap) := by
    intro V φ hφ
    have hmap : ∀ x ∈ V, Φ (Q (φ x)) = φ x := fun x hx => (hCW _ (hφ.mapsTo hx)).2
    have hsm : ContDiffOn ℝ ∞ (Q ∘ φ) V :=
      hQs.comp hφ.contDiffOn fun x hx => (hCW _ (hφ.mapsTo hx)).1
    refine isPositiveChart_comp_swap hφ.isOpen hsm (fun x hx y hy hxy => hφ.injOn hx hy (by
      rw [← hmap x hx, ← hmap y hy]
      exact congrArg Φ hxy)) (fun V' hV' hV'o => ?_) fun x hx => ?_
    · obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hV' hV'o
      refine ⟨Φ ⁻¹' U, hU.preimage hΦs.continuous, ?_⟩
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 : φ x ∈ φ '' V' := ⟨x, hx, rfl⟩
        rw [hUeq] at h1
        simp only [mem_inter_iff, mem_preimage, Function.comp_apply, hmap x (hV' hx)]
        exact h1
      · intro hz
        have h1 : Φ z ∈ φ '' V' := by rw [hUeq]; exact hz
        obtain ⟨x, hx, hxz⟩ := h1
        exact ⟨x, hx, by rw [Function.comp_apply, hxz, hQΦ]⟩
    · have hd : DifferentiableAt ℝ (Q ∘ φ) x :=
        (hsm.differentiableOn (by simp) x hx).differentiableAt (hφ.isOpen.mem_nhds hx)
      have e : fderiv ℝ φ x = (fderiv ℝ Φ (Q (φ x))).comp (fderiv ℝ (Q ∘ φ) x) := by
        refine Eq.trans (Filter.EventuallyEq.fderiv_eq (f := Φ ∘ Q ∘ φ) ?_)
          (fderiv_comp x (g := Φ) (hΦs.differentiable (by simp) _) hd)
        filter_upwards [hφ.isOpen.mem_nhds hx] with y hy
        exact (hmap y hy).symm
      have h1 := hφ.wedge_pos hx
      rw [e] at h1
      rw [hrawv, Function.comp_apply, hmap x hx]
      exact h1
  have hchart : ∀ z ∈ Φ ⁻¹' C.carrier, ∃ V φ, IsPositiveChart (Φ ⁻¹' C.carrier) raw V φ ∧
      IsPositiveChart (Φ ⁻¹' C.carrier) co V φ ∧ z ∈ φ '' V := by
    intro z hz
    by_cases h0 : z.2 < ε₀ ∧ z.2 < 1 / 2
    · exact hbchart z hz h0
    by_cases h1 : 1 - ε₁ < z.2 ∧ 1 / 2 < z.2
    · exact htchart z hz h1
    have hza : a < z.2 := by
      by_contra hle
      exact h0 ⟨by linarith, by linarith⟩
    have hzb : z.2 < 1 - b := by
      by_contra hle
      exact h1 ⟨by linarith, by linarith⟩
    obtain ⟨V, φ, hφ, q, hq, hqz⟩ := C.exists_chart' _ hz
    have hψ := hpull hφ
    obtain ⟨V', hV'⟩ : ∃ V', V' = Prod.swap ⁻¹' V ∩
        (fun x => (((Q ∘ φ) ∘ Prod.swap) x).2) ⁻¹' Ioo a (1 - b) := ⟨_, rfl⟩
    have hV'o : IsOpen V' := hV' ▸ (continuous_snd.comp_continuousOn
      hψ.contDiffOn.continuousOn).isOpen_inter_preimage hψ.isOpen isOpen_Ioo
    have hψ' := hψ.mono (hV' ▸ inter_subset_left) hV'o
    refine ⟨V', _, hψ', hψ'.of_inter_eq isOpen_univ rfl (fun _ _ => trivial) fun x hx => ?_,
      q.swap, ?_, ?_⟩
    · rw [hV'] at hx
      have hx1 := hx.2.1
      have hx2 := hx.2.2
      simp only [hco]
      rw [if_neg (not_lt.2 hx1.le), if_neg (not_lt.2 hx2.le)]
    · rw [hV']
      refine ⟨by simpa using hq, ?_⟩
      simp only [mem_preimage, Function.comp_apply, Prod.swap_swap, hqz, hQΦ]
      exact ⟨hza, hzb⟩
    · simp only [Function.comp_apply, Prod.swap_swap, hqz, hQΦ]
  -- the surface
  have hsurf : Φ ⁻¹' C.carrier ∩ {z | 0 ≤ z.2 ∧ z.2 ≤ 1} = Q '' C.surface := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨Φ z, ⟨hz, by simpa [hsnd] using hz'⟩, hQΦ z⟩
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine ⟨by simpa [(hCW w hw).2] using hw, ?_⟩
      simpa [hQ] using hw'
  have hQc : ContinuousOn Q C.carrier :=
    hQs.continuousOn.mono fun w hw => (hCW w hw).1
  let S : LinkCobordism k k' :=
    { carrier := Φ ⁻¹' C.carrier
      coframe := co
      exists_chart' := fun z hz => by
        obtain ⟨V, φ, -, h, hz'⟩ := hchart z hz
        exact ⟨V, φ, h, hz'⟩
      isCompact' := hsurf ▸ C.isCompact'.image_of_continuousOn (hQc.mono inter_subset_left)
      bottom' := ⟨a, ha, fun t ht => ⟨fun x => hbot t ⟨by linarith, by linarith⟩ x, fun i s => by
        rw [Subsingleton.elim i 0]
        simp [hco, ht, hv]⟩⟩
      top' := ⟨b, hb0, fun t ht => ⟨fun x => htop t ⟨by linarith, by linarith⟩ x, fun i s => by
        rw [Subsingleton.elim i 0]
        simp [hco, show ¬ t < a by linarith, ht, hv']⟩⟩ }
  have hpush : ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ},
      IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart C.carrier C.coframe (Prod.swap ⁻¹' V) ((Φ ∘ φ) ∘ Prod.swap) := by
    intro V φ hφ
    refine isPositiveChart_comp_swap hφ.isOpen (hΦs.comp_contDiffOn hφ.contDiffOn)
      (hΦinj.comp_injOn hφ.injOn) (fun V' hV' hV'o => ?_) fun x hx => ?_
    · obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hV' hV'o
      refine ⟨W ∩ Q ⁻¹' U, hQs.continuousOn.isOpen_inter_preimage hWo hU, ?_⟩
      rw [image_comp, hUeq]
      ext w
      constructor
      · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
        exact ⟨hz, hΦW z, by rw [mem_preimage, hQΦ]; exact hzU⟩
      · rintro ⟨hw, -, hwU⟩
        exact ⟨Q w, ⟨by simpa [S, (hCW w hw).2] using hw, hwU⟩, (hCW w hw).2⟩
    · obtain ⟨V₀, χ, hχ1, hχ2, r, hr, hrx⟩ := hchart (φ x) (hφ.mapsTo hx)
      have h1 : 0 < wedge (raw (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) :=
        IsPositiveChart.wedge_pos_of_common hφ hχ2 hχ1 hx hr hrx.symm
      rw [hrawv] at h1
      rw [fderiv_comp x (hΦs.differentiable (by simp) _) (hφ.differentiableAt hx)]
      exact h1
  have hcrit' : ∀ {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ},
      DifferentiableAt ℝ (fun r => (φ r).2) q → fderiv ℝ (fun r => (φ r).2) q = 0 →
      fderiv ℝ (fun r => (((Φ ∘ φ) ∘ Prod.swap) r).2) q.swap = 0 := by
    intro φ q hd hcrit
    simp only [Function.comp_apply, hsnd]
    have h1 : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q.swap :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have h2 : HasFDerivAt (fun r => (φ r).2) (0 : ℝ × ℝ →L[ℝ] ℝ) q.swap.swap := by
      rw [Prod.swap_swap, ← hcrit]
      exact hd.hasFDerivAt
    have h3 := h2.comp q.swap h1
    rw [ContinuousLinearMap.zero_comp] at h3
    exact h3.fderiv
  refine ⟨k, k', S, hKk, hKk', ?_, fun hM V φ hφ q hq hcrit => ?_,
    fun hC V φ hφ q hq hcrit => hC _ _ (hpush hφ) q.swap (by simpa using hq) (hcrit'
      (contDiffAt_snd.comp q (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq))
        |>.differentiableAt (n := ∞) (by simp)) hcrit), ?_⟩
  · exact ⟨{
      toFun := fun z => ⟨Φ z.1, z.2.1, by simpa [hsnd] using z.2.2⟩
      invFun := fun w => ⟨Q w.1, by simpa [S, (hCW _ w.2.1).2] using w.2.1,
        by simpa [hQ] using w.2.2⟩
      left_inv := fun z => Subtype.ext (hQΦ _)
      right_inv := fun w => Subtype.ext (hCW _ w.2.1).2
      continuous_toFun := (hΦs.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hQc.comp_continuous continuous_subtype_val
        fun w => w.2.1).subtype_mk _ }⟩
  · -- the height is Morse
    have hg : (fun r => (((Φ ∘ φ) ∘ Prod.swap) r).2) = fun r => (φ r.swap).2 :=
      funext fun r => hsnd _
    have hsm : ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
      contDiffAt_snd.comp q (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq))
    refine injective_fderiv_fderiv_of_comp_swap
      ((hsm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) ?_
    have hM' := C.isMorse_iff.1 hM
    exact (hg ▸ hM' _ _ (hpush hφ) q.swap (by simpa using hq)
      (hcrit' (hsm.differentiableAt (by simp)) hcrit) :)
  · -- the maxima
    have hiff : ∀ z, Φ z ∈ C.carrier →
        (IsLocalMaxOn Prod.snd (Φ ⁻¹' C.carrier) z ↔ IsLocalMaxOn Prod.snd C.carrier (Φ z)) := by
      intro z hz
      constructor
      · intro h
        have ht : Tendsto Q (𝓝[C.carrier] (Φ z)) (𝓝[Φ ⁻¹' C.carrier] z) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => by
            simpa [(hCW w hw).2] using hw⟩
          have := (hQc _ hz).tendsto
          rwa [hQΦ] at this
        filter_upwards [ht.eventually h, self_mem_nhdsWithin] with w hw hwC
        rw [hsnd, ← (hCW w hwC).2, hsnd]
        exact hw
      · intro h
        have ht : Tendsto Φ (𝓝[Φ ⁻¹' C.carrier] z) (𝓝[C.carrier] (Φ z)) :=
          tendsto_nhdsWithin_iff.2 ⟨hΦs.continuous.continuousWithinAt,
            eventually_nhdsWithin_of_forall fun w hw => hw⟩
        filter_upwards [ht.eventually h] with w hw
        simpa [hsnd] using hw
    have heq : {z | z ∈ S.carrier ∧ 0 < z.2 ∧ z.2 < 1 ∧ IsLocalMaxOn Prod.snd S.carrier z} =
        Φ ⁻¹' C.maxima := by
      ext z
      show (Φ z ∈ C.carrier ∧ _) ↔ (Φ z ∈ C.carrier ∧ _)
      rw [hsnd]
      exact and_congr_right fun hz => and_congr_right fun _ => and_congr_right fun _ => hiff z hz
    rw [heq, encard_preimage_of_injective_subset_range hΦinj]
    exact fun w hw => ⟨Q w, (hCW w hw.1).2⟩

end SphereCobordism

end Knot
