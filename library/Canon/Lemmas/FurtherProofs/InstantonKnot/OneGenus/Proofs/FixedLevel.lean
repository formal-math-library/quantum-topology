/-
The gluing map of a fibred closure is isotopic to a diffeomorphism that fixes a level.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.CurveNormalForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.IsotopicCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.UnturnedIsotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.UnturnedTorus

/-!
# Diffeomorphisms that fix a level

A homeomorphism of a closed oriented surface keeps a map to the circle up to a logarithm, and a
level of this map, a circle, up to a homotopy along which the logarithm returns to zero. Then it is
isotopic to a diffeomorphism that keeps a smooth map to the circle with the same class and is the
identity on a regular level of it, a smooth curve off finitely many given points; along the isotopy
the logarithm of the smooth map continues and ends at zero.

## Main results

* `InstantonKnot.exists_logarithm_homotopy`: logarithms along a homotopy.
* `InstantonKnot.exists_isotopy_fixed_level`: the diffeomorphism, the smooth map and the isotopy.
-/

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff unitInterval
open Canon (IsAnnularBand SimpleClosedCurve)
open Surface (LoopHomotopic)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S]

/-- Along a homotopy from a map that keeps a map to the circle up to a logarithm to a map that keeps
it, the logarithm continues and ends in full turns. -/
theorem exists_logarithm_homotopy [ConnectedSpace S] {v : C(S, Circle)} {φ f : C(S, S)}
    (H : φ.Homotopy f) (hf : ∀ p, v (f p) = v p) {V₀ : C(S, ℝ)}
    (hV₀ : ∀ p, v (φ p) = v p * Circle.exp (V₀ p)) :
    ∃ (V : C(I × S, ℝ)) (k : ℤ), (∀ x, v (H x) = v x.2 * Circle.exp (V x)) ∧
      (∀ p, V (0, p) = V₀ p) ∧ ∀ p, V (1, p) = k * (2 * Real.pi) := by
  let Q : C(I × S, Circle) := ⟨fun x => v (H x) / v x.2, by fun_prop⟩
  have hQ0 : ∀ p, Q (0, p) = Circle.exp (V₀ p) := fun p => by
    show v (H (0, p)) / v p = _
    rw [H.apply_zero, hV₀, mul_div_cancel_left]
  let V := Circle.isCoveringMap_exp.liftHomotopy Q V₀ hQ0
  have hV : ∀ x, Circle.exp (V x) = v (H x) / v x.2 :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Q V₀ hQ0)
  have h1 : ∀ p, Circle.exp (V (1, p)) = 1 := fun p => by
    rw [hV, H.apply_one, hf, div_self']
  obtain ⟨p₀⟩ : Nonempty S := inferInstance
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (h1 p₀)
  refine ⟨V, k, fun x => by rw [hV, mul_div_cancel],
    Circle.isCoveringMap_exp.liftHomotopy_zero Q V₀ hQ0, fun p => ?_⟩
  rw [← hk]
  exact Circle.isCoveringMap_exp.const_of_comp (g := fun p => V (1, p)) (by fun_prop)
    (fun p q => (h1 p).trans (h1 q).symm) p p₀

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A homeomorphism of a surface that keeps a map to the circle up to a logarithm, and a circle that
is a level of the map up to a homotopy with zero logarithm, is isotopic to a diffeomorphism that
keeps a smooth map of the same class and is the identity on a regular level of it. -/
theorem exists_isotopy_fixed_level {g : ℕ} (hg : 0 < g) (s : Surface.ClosedOriented S g)
    {φ : S ≃ₜ S} (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {P : Set S}
    (hP : P.Finite) {η : S → ℂ} (hη : Continuous η) (hη1 : ∀ p, ‖η p‖ = 1)
    (hηn : ¬∃ θ : C(S, ℝ), ∀ p, η p = Complex.exp (θ p * Complex.I)) {c : C(Circle, S)}
    (hc : Injective c) (hcη : ∀ p, η p = 1 ↔ p ∈ range c) {ν : C(S, ℝ)}
    (hν : ∀ p, η (φ p) = η p * Complex.exp (ν p * Complex.I)) {ρ : Circle ≃ₜ Circle}
    {L : C(I × Circle, S)} (hL0 : ∀ z, L (0, z) = φ (c z)) (hL1 : ∀ z, L (1, z) = c (ρ z))
    {w : C(I × Circle, ℝ)} (hw : ∀ x, η (L x) = Complex.exp (w x * Complex.I))
    (hw0 : ∀ z, w (0, z) = ν (c z)) (hw1 : ∀ z, w (1, z) = 0) :
    ∃ (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (H : C(I × S, S)) (e : S → ℂ) (κ : C(S, ℝ)) (W : C(I × S, ℝ)),
      s.orientation.Preserves s.orientation f ∧ (∀ p ∈ P, f p = p) ∧ (∀ p, H (0, p) = φ p) ∧
      (∀ p, H (1, p) = f p) ∧ (∀ t, Bijective fun p => H (t, p)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧ (∀ p, e p = η p * Complex.exp (κ p * Complex.I)) ∧
      (∀ p, e (f p) = e p) ∧ IsConnected {p | e p = 1} ∧
      (∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) ∧
      (∀ t p, e (H (t, p)) = e p * Complex.exp (W (t, p) * Complex.I)) ∧
      (∀ p, W (1, p) = 0) ∧ ∀ p, W (0, p) = ν p + κ (φ p) - κ p := by
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  -- the map to the circle
  let y : C(S, Circle) :=
    ⟨fun p => ⟨η p, mem_sphere_zero_iff_norm.2 (hη1 p)⟩, hη.subtype_mk _⟩
  have hy : ∀ p, (y p : ℂ) = η p := fun _ => rfl
  have hyn : ¬IsNull y := fun ⟨F, hF⟩ => hηn ⟨F, fun p => by rw [← hy, hF, Circle.coe_exp]⟩
  have hy1 : ∀ p, y p = 1 ↔ p ∈ range c := fun p => by rw [← hcη, ← Circle.coe_inj, hy]; rfl
  have hyφ : ∀ p, y (φ p) = y p * Circle.exp (ν p) := fun p => Circle.ext (by
    rw [Circle.coe_mul, Circle.coe_exp, hy, hy, hν])
  have hcu : range c ≠ univ := fun h => hyn ⟨0, fun p => by
    rw [(hy1 p).2 (h ▸ mem_univ p), ContinuousMap.zero_apply, Circle.exp_zero]⟩
  obtain ⟨h, G, γ, hG, hγ, hγP⟩ := exists_isotopy_smooth_curve s hP hc hcu
  -- the smooth curve as a level
  let u : C(S, Circle) := .const S (-1) * y.comp (h.symm : C(S, S))
  have hu1 : ∀ x, u x = -1 ↔ x ∈ γ.range := fun x => by
    rw [← hγ, h.image_eq_preimage_symm, mem_preimage, ← hy1]
    show -1 * y (h.symm x) = -1 ↔ _
    simp
  have hhy : pullback (h : C(S, S)) (cls y) = cls y := by
    rw [← pullback_eq_of_homotopic ⟨G⟩, pullback_id]
  have huy : cls u = cls y := by
    rw [cls_mul, cls_eq_zero_iff.2 (isNull_const _), zero_add, ← pullback_cls, ← hhy,
      ← pullback_comp, hhy]
    convert pullback_id (cls y)
    ext x
    exact h.apply_symm_apply x
  have hu : ¬IsNull u := by rwa [← cls_eq_zero_iff, huy, cls_eq_zero_iff]
  have hφu : cls (u.comp (φ : C(S, S))) = cls u := by
    rw [← pullback_cls, huy, pullback_cls, cls_eq_cls_iff]
    exact ⟨ν, fun p => by
      rw [ContinuousMap.div_apply, ContinuousMap.comp_apply, div_eq_iff_eq_mul']
      exact hyφ p⟩
  -- the curve is kept up to homotopy
  let l : C(Circle, S) := (h : C(S, S)).comp c
  have hl : Injective l := h.injective.comp hc
  have hlγ : range l = γ.range := (range_comp h c).trans hγ
  have hφγ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (fun t => φ (γ t)) fun t => γ (ε * t) := by
    obtain ⟨r, hr⟩ := exists_homeomorph_circle γ.contMDiff_toFun.continuous γ.periodic
      γ.injective_mod hl hlγ
    have hcl : c.Homotopic l := .comp ⟨G⟩ (.refl c)
    have h1 : ((φ : C(S, S)).comp c).Homotopic (c.comp (ρ : C(Circle, Circle))) := ⟨L, hL0, hL1⟩
    have h2 := loopHomotopic_circle (((ContinuousMap.Homotopic.comp (.refl (φ : C(S, S)))
      hcl.symm).trans (h1.trans (hcl.comp (.refl _)))).comp (.refl (r : C(Circle, Circle))))
    obtain ⟨ε, hε, h3⟩ := exists_sign_loopHomotopic_circle (r.trans (ρ.trans r.symm))
    have h4 := h3.comp (l.comp (r : C(Circle, Circle))).continuous
    simp only [← hr]
    refine ⟨ε, hε, h2.trans ?_⟩
    convert h4 with t
    · exact congrArg l (r.apply_symm_apply _).symm
    · rfl
  obtain ⟨e, he, f, h0, hcls, heP, hf, hfP, hfe, ⟨H⟩⟩ :=
    exists_band_isotopic hg s hφ hP hu hu1 hγP hφu hφγ
  -- the map across the band
  let v : C(S, Circle) := .const S (-1) * across he
  have hv : ∀ p, (v p : ℂ) = -(IsAnnularBand.dualMap e p : ℂ) := fun p => by
    show ((-1 * IsAnnularBand.dualMap e p : Circle) : ℂ) = _
    simp
  have hv1 : ∀ p, (v p : ℂ) = 1 ↔ across he p = -1 := fun p => by
    rw [← Circle.coe_inj, hv, neg_eq_iff_eq_neg]
    rfl
  have hcore : ∀ p, across he p = -1 ↔ p ∈ γ.range := fun p => by
    rw [across_eq_neg_one_iff]
    simp only [h0]
    rfl
  have hne {p : S} (h1 : across he p = -1) : across he p ≠ 1 := fun h2 => by
    have h3 := congrArg ((↑) : Circle → ℂ) (h1.symm.trans h2)
    norm_num at h3
  obtain ⟨κ, hκ⟩ : ∃ κ : C(S, ℝ), ∀ p, v p = y p * Circle.exp (κ p) := by
    obtain ⟨κ, hκ⟩ := cls_eq_cls_iff.1 (show cls v = cls y by
      rw [cls_mul, cls_eq_zero_iff.2 (isNull_const _), zero_add, hcls, huy])
    exact ⟨κ, fun p => by rw [← hκ, ContinuousMap.div_apply, mul_div_cancel]⟩
  have hvf : ∀ p, v (f p) = v p := fun p => by
    show -1 * across he (f p) = -1 * across he p
    congr 1
    by_cases h1 : across he p = 1
    · by_contra h2
      exact h2 (by rw [f.injective (hfe (f p) (h1 ▸ h2))])
    · rw [hfe p h1]
  let V₀ : C(S, ℝ) := ν + κ.comp (φ : C(S, S)) - κ
  have hV₀ : ∀ p, v (φ p) = v p * Circle.exp (V₀ p) := fun p => by
    rw [hκ, hκ, hyφ, mul_assoc, mul_assoc, ← Circle.exp_add, ← Circle.exp_add]
    congr 2
    simp [V₀]
  obtain ⟨V, m, hV, hV0, hV1⟩ := exists_logarithm_homotopy H.toHomotopy hvf hV₀
  obtain ⟨H', W, hH', hW, hW0, hW1⟩ : ∃ (H' : (φ : C(S, S)).Homotopy (f.toHomeomorph : C(S, S)))
      (W : C(I × S, ℝ)), (∀ t, Bijective fun p => H' (t, p)) ∧
        (∀ x, v (H' x) = v x.2 * Circle.exp (W x)) ∧ (∀ p, W (0, p) = V₀ p) ∧
          ∀ p, W (1, p) = 0 := by
    obtain rfl | hg2 : 1 = g ∨ 2 ≤ g := by omega
    · obtain ⟨T⟩ := WaldhausenSphere.nonempty_torus_homeomorph s.isOfType
      obtain ⟨d, -, hd, hd1⟩ := Canon.exists_dual s.orientation.toOther isOpen_univ
        (subset_univ (he.parallel 0).range) (by
          rw [← compl_eq_univ_sdiff]
          exact isPreconnected_compl_core he (by
            rwa [← cls_eq_zero_iff, hcls, cls_eq_zero_iff]))
      obtain ⟨b, hb, θ, hθ, hθ1, hbθ⟩ := PropertyP.exists_dualMap_hasDegree_one he d hd hd1
      have hvb : PropertyP.HasDegree (fun x => (v x : ℂ)) b 1 := by
        refine ⟨fun t => θ t + 1 / 2, by fun_prop, fun t => ?_, fun t => ?_⟩
        · show θ (t + 1) + 1 / 2 = θ t + 1 / 2 + (1 : ℤ)
          rw [hθ1]
          ring
        · refine (hv (b t)).trans ((congrArg Neg.neg (hbθ t)).trans ?_)
          rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
          push_cast
          ring_nf
      obtain ⟨H', W, hH', hW, hW0, hW1⟩ := exists_homotopy_unturned T H.toHomotopy H.prop hV hV1
        hb.continuous hb.periodic hvb
      exact ⟨H', W, hH', hW, fun p => (hW0 p).trans (hV0 p), hW1⟩
    · have hm : m = 0 := by
        refine eq_zero_of_homotopy hg2 s H.toHomotopy hV hV1 (c := c) (x := (h : C(S, S)).comp c)
          (κ := κ.comp c) (ρ := ρ) (w := w + κ.comp L) ?_
          (ContinuousMap.Homotopic.comp ⟨G⟩ (.refl c)) (fun z => ?_) (fun z => ?_) ⟨L, hL0, hL1⟩
          (fun x => ?_) (fun z => ?_) fun z => ?_
        · exact fun h1 =>
            not_nullhomotopic s.orientation hu hu1 hl hlγ (h1.comp_right (h : C(S, S)))
        · exact hfe _ (hne ((hcore _).2 (hγ.subset (mem_image_of_mem _ (mem_range_self z)))))
        · rw [hκ, (hy1 _).2 (mem_range_self z), one_mul]
          rfl
        · have h1 : y (L x) = Circle.exp (w x) := Circle.ext ((hw x).trans (Circle.coe_exp _).symm)
          exact (hκ _).trans (h1 ▸ (Circle.exp_add _ _).symm)
        · simp [hV0, V₀, hL0, hw0]
        · simp [hL1, hw1]
      exact ⟨H.toHomotopy, V, H.prop, hV, hV0, fun p => by rw [hV1, hm]; simp⟩
  refine ⟨f, H', fun p => v p, κ, W, hf, hfP, H'.apply_zero, H'.apply_one, hH', ?_, fun p => ?_,
    fun p => congrArg ((↑) : Circle → ℂ) (hvf p), ?_, fun p hp => ⟨fun hpP => ?_, ?_, ?_⟩,
    fun t p => ?_, hW1, fun p => ?_⟩
  · simp only [hv]
    exact he.contMDiff_dualMap.neg
  · exact (congrArg ((↑) : Circle → ℂ) (hκ p)).trans (by rw [Circle.coe_mul, Circle.coe_exp, hy])
  · simp only [hv1, hcore]
    exact isConnected_range γ.contMDiff_toFun.continuous
  · exact disjoint_left.1 hγP ((hcore p).1 ((hv1 p).1 hp)) hpP
  · exact hfe p (hne ((hv1 p).1 hp))
  · have h1 : (fun p => (v p : ℂ)) = -fun p => (IsAnnularBand.dualMap e p : ℂ) := funext hv
    rw [h1, mfderiv_neg]
    exact neg_ne_zero.2 (PropertyP.mfderiv_dualMap_ne_zero he (hne ((hv1 p).1 hp)))
  · exact (congrArg ((↑) : Circle → ℂ) (hW (t, p))).trans (by rw [Circle.coe_mul, Circle.coe_exp])
  · exact hW0 p

end FurtherProofs.InstantonKnot
