/-
Invariance of the peripheral pairs of knots in the 3-sphere: diffeomorphisms of the sphere, mirror
images, isotopy.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TubeChange

/-!
# Invariance of peripheral pairs

The group of a knot in the 3-sphere together with a peripheral pair, a meridian and the
longitude (`Knot.IsPeripheralPair`), does not depend on the choices made and is an invariant of
the isotopy class of the knot; a mirror image has the same group and the same longitude, and the
inverse meridian.

## Main results

* `Knot.IsPeripheralPair.exists_path`: two peripheral pairs of one knot, at any two base points,
  are carried to one another along one path of the complement.
* `Knot.isPeripheralPair_mapDiffeo_iff`: an orientation-preserving diffeomorphism `Φ` of the
  sphere carries the peripheral pairs of `K` exactly to the peripheral pairs of `Φ ∘ K`;
  `Knot.isPeripheralPair_mapDiffeo_iff_of_reverses`: an orientation-reversing one inverts the
  meridian and keeps the longitude.
* `Knot.Link.IsotopicB.exists_homeomorph_isPeripheralPair`: for isotopic knots, a homeomorphism
  of the complements matches the peripheral pairs.
* `Knot.Link.IsotopicB.exists_mulEquiv_of_isPeripheralPair`: for isotopic knots, any peripheral
  pair of the one is carried to any peripheral pair of the other by an isomorphism of the groups.
* `Knot.IsPeripheralPair.exists_mulEquiv_mapDiffeo_of_reverses`: for the mirror image of a knot
  under an orientation-reversing diffeomorphism of the sphere, an isomorphism of the groups
  carries the meridian to the inverse of the meridian and the longitude to the longitude.

The tubes of `Φ ∘ K` are the images of the tubes of `K` (`Knot.Tube.exists_tube_of_mapDiffeo`);
for a reflection the image tube is conjugated, `(t, w) ↦ Φ (T (t, conj w))`, to make it preserve
the orientation again, which reverses the meridian circle and keeps the parallel.  Isotopies are
reduced to diffeomorphisms by the isotopy extension theorem on the sphere.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

/-- Carrying the class of a loop along a path and applying a continuous map: if the map `c`
carries the loop `l'` to the loop `l` point by point, it carries the class of `l'`, moved along a
path `γ`, to the class of `l` moved along the image of `γ`. -/
theorem FundamentalGroup.map_fundamentalGroupMulEquivOfPath_mk {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (c : C(X, Y)) {b' x : X} {b : Y} (hb : c b' = b) (l' : Path b' b')
    (l : Path b b) (hl : ∀ s, c (l' s) = l s) (γ : Path b' x) :
    FundamentalGroup.map c x
        (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l'))) =
      fundamentalGroupMulEquivOfPath ((γ.map c.continuous).cast hb.symm rfl)
        (fromPath (Path.Homotopic.Quotient.mk l)) := by
  rw [map_fundamentalGroupMulEquivOfPath]
  exact fundamentalGroupMulEquivOfPath_mk_congr hb (l'.map c.continuous) l hl _ _ (fun s => rfl)

namespace Knot

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The points of the meridian loop of a tube: `s ↦ T i (0, e^{2πis})`. -/
theorem Tube.coe_torusLoop_meridian {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n)
    (s : unitInterval) :
    (T.torusLoop i 1 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
  show T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
    Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
  simp

/-- The points of the parallel loop of a tube: `s ↦ T i (2πs, 1)`. -/
theorem Tube.coe_torusLoop_parallel {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n)
    (s : unitInterval) :
    (T.torusLoop i 0 1 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (2 * Real.pi * s, 1) := by
  show T i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
    Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
  simp

/-- **The peripheral pair does not depend on the tube or on the base point**: two peripheral
pairs of a knot of the 3-sphere, at any two base points, are carried to one another along one
path of the complement. -/
theorem IsPeripheralPair.exists_path {x y : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} {μ' ℓ' : FundamentalGroup K.complement y}
    (h : IsPeripheralPair K μ ℓ) (h' : IsPeripheralPair K μ' ℓ') :
    ∃ δ : Path x y, fundamentalGroupMulEquivOfPath δ μ = μ' ∧
      fundamentalGroupMulEquivOfPath δ ℓ = ℓ' := by
  obtain ⟨T, hz, hT, γ, rfl, rfl⟩ := h
  obtain ⟨T', hz', hT', γ', rfl, rfl⟩ := h'
  obtain ⟨δ, hδ1, hδ2⟩ := T'.exists_path_meridian_parallel_of_isZeroFramed T hT' hT hz' hz 0
    (T'.torusLoop 0 1 0) (T'.torusLoop 0 0 1) (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
    (T'.coe_torusLoop_meridian 0) (T'.coe_torusLoop_parallel 0) (T.coe_torusLoop_meridian 0)
    (T.coe_torusLoop_parallel 0)
  refine ⟨γ.symm.trans (δ.trans γ'), ?_, ?_⟩
  · rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
      fundamentalGroupMulEquivOfPath_trans]
    exact congrArg _ hδ1
  · rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
      fundamentalGroupMulEquivOfPath_trans]
    exact congrArg _ hδ2

section Diffeomorph

/-- Every tube of the image of a link under a diffeomorphism of the 3-sphere is the image of a
tube of the link: the tube read through the inverse diffeomorphism, which is zero-framed exactly
when the given tube is, and preserves an orientation as soon as the given tube preserves one that
the inverse diffeomorphism carries to it. -/
theorem Tube.exists_tube_of_mapDiffeo {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (T' : Tube (L.mapDiffeo Φ)) :
    ∃ T : Tube L, (∀ i p, T i p = Φ.symm (T' i p)) ∧ (T.IsZeroFramed ↔ T'.IsZeroFramed) ∧
      ∀ o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        o'.Preserves o Φ.symm → T'.PreservesOrientation o' → T.PreservesOrientation o := by
  have key : ∀ (L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (_ : L₂ = L)
      (T₂ : Tube L₂), ∃ T : Tube L, (∀ i p, T i p = T₂ i p) ∧
        (T.IsZeroFramed ↔ T₂.IsZeroFramed) ∧
        ∀ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          T₂.PreservesOrientation o → T.PreservesOrientation o := by
    rintro L₂ rfl T₂
    exact ⟨T₂, fun _ _ => rfl, Iff.rfl, fun _ h => h⟩
  obtain ⟨T, h1, h2, h3⟩ := key _ (Link.mapDiffeo_mapDiffeo_symm L Φ) (T'.mapDiffeo Φ.symm)
  exact ⟨T, h1, h2.trans (T'.isZeroFramed_mapDiffeo_iff Φ.symm),
    fun o o' hΦ hT' => h3 o (hT'.mapDiffeo hΦ)⟩

variable (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- **Peripheral pairs under an orientation-preserving diffeomorphism.**  Let `Φ` be a
diffeomorphism of the 3-sphere that preserves the orientation.  A pair of elements of the group
of the image knot `Φ ∘ K` is a peripheral pair exactly when its image under the homeomorphism of
complements induced by `Φ⁻¹` is a peripheral pair of `K`. -/
theorem isPeripheralPair_mapDiffeo_iff
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {x : (K.mapDiffeo Φ).complement} (μ ℓ : FundamentalGroup (K.mapDiffeo Φ).complement x) :
    IsPeripheralPair (K.mapDiffeo Φ) μ ℓ ↔
      IsPeripheralPair K
        (FundamentalGroup.map
          (K.mapDiffeoComplementHomeomorph Φ : C((K.mapDiffeo Φ).complement, K.complement)) x μ)
        (FundamentalGroup.map
          (K.mapDiffeoComplementHomeomorph Φ : C((K.mapDiffeo Φ).complement, K.complement))
          x ℓ) := by
  set c := K.mapDiffeoComplementHomeomorph Φ with hc
  constructor
  · rintro ⟨T', hz', hT', γ', rfl, rfl⟩
    obtain ⟨T, h1, h2, h3⟩ := Tube.exists_tube_of_mapDiffeo Φ T'
    have hΦ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ.symm :=
      Manifold.Orientation.Preserves.of_inverse hΦ Φ.apply_symm_apply
        (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
    have hb : (c : C((K.mapDiffeo Φ).complement, K.complement)) (T'.basePoint 0) =
        T.basePoint 0 := Subtype.ext (h1 0 (0, 1)).symm
    refine ⟨T, h2.2 hz', h3 _ _ hΦ' hT', (γ'.map c.continuous).cast hb.symm rfl, ?_, ?_⟩
    · exact (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb (T'.torusLoop 0 1 0)
        (T.torusLoop 0 1 0) (fun s => Subtype.ext (h1 0 _).symm) γ').symm
    · exact (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb (T'.torusLoop 0 0 1)
        (T.torusLoop 0 0 1) (fun s => Subtype.ext (h1 0 _).symm) γ').symm
  · rintro ⟨T, hz, hT, γ, hμ, hℓ⟩
    have hb : (c : C((K.mapDiffeo Φ).complement, K.complement)) ((T.mapDiffeo Φ).basePoint 0) =
        T.basePoint 0 := Subtype.ext (Φ.symm_apply_apply _)
    have hb' : (T.mapDiffeo Φ).basePoint 0 = c.symm (T.basePoint 0) := by
      rw [← hb]
      exact (c.symm_apply_apply _).symm
    refine ⟨T.mapDiffeo Φ, (T.isZeroFramed_mapDiffeo_iff Φ).2 hz, hT.mapDiffeo hΦ,
      (γ.map c.symm.continuous).cast hb' (c.symm_apply_apply x).symm, ?_, ?_⟩
    · apply (FundamentalGroup.map_homeomorph_bijective c x).1
      rw [← hμ]
      refine (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb ((T.mapDiffeo Φ).torusLoop 0 1 0)
        (T.torusLoop 0 1 0) (fun s => Subtype.ext (Φ.symm_apply_apply _)) _).trans ?_
      congr 2
      ext s
      simp
    · apply (FundamentalGroup.map_homeomorph_bijective c x).1
      rw [← hℓ]
      refine (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb ((T.mapDiffeo Φ).torusLoop 0 0 1)
        (T.torusLoop 0 0 1) (fun s => Subtype.ext (Φ.symm_apply_apply _)) _).trans ?_
      congr 2
      ext s
      simp

/-- **Peripheral pairs of a mirror image.**  Let `Φ` be a diffeomorphism of the 3-sphere that
reverses the orientation, for instance a reflection.  A pair `(μ, ℓ)` of elements of the group of
the image knot `Φ ∘ K` is a peripheral pair exactly when the image of `μ` inverted, together with
the image of `ℓ`, is a peripheral pair of `K`: the image of a meridian turns the other way around
the knot, and the image of the longitude is the longitude. -/
theorem isPeripheralPair_mapDiffeo_iff_of_reverses
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    {x : (K.mapDiffeo Φ).complement} (μ ℓ : FundamentalGroup (K.mapDiffeo Φ).complement x) :
    IsPeripheralPair (K.mapDiffeo Φ) μ ℓ ↔
      IsPeripheralPair K
        (FundamentalGroup.map
          (K.mapDiffeoComplementHomeomorph Φ : C((K.mapDiffeo Φ).complement, K.complement))
          x μ)⁻¹
        (FundamentalGroup.map
          (K.mapDiffeoComplementHomeomorph Φ : C((K.mapDiffeo Φ).complement, K.complement))
          x ℓ) := by
  set c := K.mapDiffeoComplementHomeomorph Φ with hc
  constructor
  · rintro ⟨T', hz', hT', γ', rfl, rfl⟩
    obtain ⟨T₀, h1, h2, h3⟩ := Tube.exists_tube_of_mapDiffeo Φ T'
    have h0 : (-Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ.symm :=
      Manifold.Orientation.Preserves.of_inverse
        (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)
        Φ.apply_symm_apply (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
    have hΦ' : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3)
        Φ.symm := by
      have h0' : (-Manifold.sphereOrientation 3).Preserves (-(-Manifold.sphereOrientation 3))
          Φ.symm := by
        rw [Manifold.Orientation.neg_neg]
        exact h0
      exact Manifold.Orientation.preserves_neg_neg_iff.1 h0'
    have hT : T₀.conj.PreservesOrientation (Manifold.sphereOrientation 3) := by
      intro j
      have h4 := Tube.conj_preserves_neg (h3 _ _ hΦ' hT' j)
      rwa [Manifold.Orientation.neg_neg] at h4
    have hb : (c : C((K.mapDiffeo Φ).complement, K.complement)) (T'.basePoint 0) =
        T₀.conj.basePoint 0 := by
      apply Subtype.ext
      show Φ.symm (T' 0 (0, 1)) = T₀ 0 (0, (starRingEnd ℂ) 1)
      rw [map_one, h1]
    have hm : ∀ s, (c : C((K.mapDiffeo Φ).complement, K.complement)) (T'.torusLoop 0 1 0 s) =
        (T₀.conj.torusLoop 0 1 0).symm s := by
      intro s
      apply Subtype.ext
      show Φ.symm (T' 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))) =
        T₀ 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * (unitInterval.symm s : ℝ)), (starRingEnd ℂ)
          (Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I)))
      rw [Link.conj_exp_meridian, unitInterval.symm_symm, h1]
      simp
    have hl : ∀ s, (c : C((K.mapDiffeo Φ).complement, K.complement)) (T'.torusLoop 0 0 1 s) =
        T₀.conj.torusLoop 0 0 1 s := by
      intro s
      apply Subtype.ext
      show Φ.symm (T' 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))) =
        T₀ 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * s), (starRingEnd ℂ)
          (Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)))
      rw [h1]
      simp
    refine ⟨T₀.conj, (Tube.isZeroFramed_conj_iff T₀).2 (h2.2 hz'), hT,
      (γ'.map c.continuous).cast hb.symm rfl, ?_, ?_⟩
    · have e := map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb (T'.torusLoop 0 1 0)
        (T₀.conj.torusLoop 0 1 0).symm hm γ'
      refine Eq.trans ?_ (congrArg (fun g => g⁻¹) e).symm
      rw [← map_inv]
      exact congrArg _ (inv_eq_iff_eq_inv.1 rfl)
    · exact (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb (T'.torusLoop 0 0 1)
        (T₀.conj.torusLoop 0 0 1) hl γ').symm
  · rintro ⟨T, hz, hT, γ, hμ, hℓ⟩
    have hT' : (T.mapDiffeo Φ).conj.PreservesOrientation (Manifold.sphereOrientation 3) := by
      intro j
      have h1 := Tube.conj_preserves_neg ((hT.mapDiffeo
        (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)) j)
      rwa [Manifold.Orientation.neg_neg] at h1
    have hb : (c : C((K.mapDiffeo Φ).complement, K.complement))
        ((T.mapDiffeo Φ).conj.basePoint 0) = T.basePoint 0 := by
      apply Subtype.ext
      show Φ.symm (Φ (T 0 (0, (starRingEnd ℂ) 1))) = T 0 (0, 1)
      rw [Φ.symm_apply_apply, map_one]
    have hb' : (T.mapDiffeo Φ).conj.basePoint 0 = c.symm (T.basePoint 0) := by
      rw [← hb]
      exact (c.symm_apply_apply _).symm
    have hm : ∀ s, (c : C((K.mapDiffeo Φ).complement, K.complement))
        ((T.mapDiffeo Φ).conj.torusLoop 0 1 0 s) = (T.torusLoop 0 1 0).symm s := by
      intro s
      apply Subtype.ext
      show Φ.symm (Φ (T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s), (starRingEnd ℂ)
          (Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))))) =
        T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * (unitInterval.symm s : ℝ)),
          Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I))
      rw [Φ.symm_apply_apply, Link.conj_exp_meridian]
      simp
    have hl : ∀ s, (c : C((K.mapDiffeo Φ).complement, K.complement))
        ((T.mapDiffeo Φ).conj.torusLoop 0 0 1 s) = T.torusLoop 0 0 1 s := by
      intro s
      apply Subtype.ext
      show Φ.symm (Φ (T 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * s), (starRingEnd ℂ)
          (Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))))) =
        T 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
      rw [Φ.symm_apply_apply]
      simp
    refine ⟨(T.mapDiffeo Φ).conj,
      (Tube.isZeroFramed_conj_iff _).2 ((T.isZeroFramed_mapDiffeo_iff Φ).2 hz), hT',
      (γ.map c.symm.continuous).cast hb' (c.symm_apply_apply x).symm, ?_, ?_⟩
    · apply (FundamentalGroup.map_homeomorph_bijective c x).1
      rw [← inv_inv (FundamentalGroup.map _ x μ), ← hμ, ← map_inv]
      refine (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb
        ((T.mapDiffeo Φ).conj.torusLoop 0 1 0) (T.torusLoop 0 1 0).symm hm _).trans ?_
      congr 2
      refine Path.ext (funext fun s => ?_)
      exact c.apply_symm_apply (γ s)
    · apply (FundamentalGroup.map_homeomorph_bijective c x).1
      refine Eq.trans ?_ hℓ
      refine (map_fundamentalGroupMulEquivOfPath_mk
        (c : C((K.mapDiffeo Φ).complement, K.complement)) hb
        ((T.mapDiffeo Φ).conj.torusLoop 0 0 1) (T.torusLoop 0 0 1) hl _).trans ?_
      congr 2
      refine Path.ext (funext fun s => ?_)
      exact c.apply_symm_apply (γ s)

end Diffeomorph

section GroupIsomorphism

/-- From a homeomorphism of complements to an isomorphism of groups that matches given peripheral
pairs: let `c` be a homeomorphism from the complement of `K'` to the complement of `K`, `(μ, ℓ)`
a peripheral pair of `K` and `(μ', ℓ')` a pair of elements of the group of `K'` whose image under
`c` is a peripheral pair of `K`.  Then an isomorphism from the group of `K` to the group of `K'`
carries `μ` to `μ'` and `ℓ` to `ℓ'`. -/
theorem IsPeripheralPair.exists_mulEquiv_of_homeomorph (c : K'.complement ≃ₜ K.complement)
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    {x' : K'.complement} {μ' ℓ' : FundamentalGroup K'.complement x'}
    (hp' : IsPeripheralPair K
      (FundamentalGroup.map (c : C(K'.complement, K.complement)) x' μ')
      (FundamentalGroup.map (c : C(K'.complement, K.complement)) x' ℓ')) :
    ∃ e : FundamentalGroup K.complement x ≃* FundamentalGroup K'.complement x',
      e μ = μ' ∧ e ℓ = ℓ' := by
  obtain ⟨δ, hδ1, hδ2⟩ := hp.exists_path hp'
  let f : FundamentalGroup K'.complement x' ≃* FundamentalGroup K.complement (c x') :=
    MulEquiv.ofBijective (FundamentalGroup.map (c : C(K'.complement, K.complement)) x')
      (FundamentalGroup.map_homeomorph_bijective c x')
  refine ⟨(fundamentalGroupMulEquivOfPath δ).trans f.symm, ?_, ?_⟩
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
    exact hδ1
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
    exact hδ2

/-- **The peripheral pair is an isotopy invariant, for the homeomorphism of complements.**  If
the knots `K` and `K'` of the 3-sphere are isotopic, some homeomorphism from the complement of
`K'` to the complement of `K` carries the peripheral pairs of `K'` exactly to the peripheral pairs
of `K`. -/
theorem Link.IsotopicB.exists_homeomorph_isPeripheralPair (h : K.IsotopicB K') :
    ∃ c : K'.complement ≃ₜ K.complement,
      ∀ (x : K'.complement) (μ ℓ : FundamentalGroup K'.complement x),
        IsPeripheralPair K' μ ℓ ↔
          IsPeripheralPair K (FundamentalGroup.map (c : C(K'.complement, K.complement)) x μ)
            (FundamentalGroup.map (c : C(K'.complement, K.complement)) x ℓ) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  exact ⟨K.mapDiffeoComplementHomeomorph (ψ 1), fun x μ ℓ =>
    isPeripheralPair_mapDiffeo_iff (ψ 1)
      ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1) μ ℓ⟩

/-- **The peripheral pair is an isotopy invariant.**  If the knots `K` and `K'` of the 3-sphere
are isotopic, then for every peripheral pair `(μ, ℓ)` of `K` and every peripheral pair `(μ', ℓ')`
of `K'`, at any base points, an isomorphism from the group of `K` to the group of `K'` carries
`μ` to `μ'` and `ℓ` to `ℓ'`: the group of a knot with its meridian and longitude is an invariant
of the isotopy class of the knot. -/
theorem Link.IsotopicB.exists_mulEquiv_of_isPeripheralPair (h : K.IsotopicB K')
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    {x' : K'.complement} {μ' ℓ' : FundamentalGroup K'.complement x'}
    (hp' : IsPeripheralPair K' μ' ℓ') :
    ∃ e : FundamentalGroup K.complement x ≃* FundamentalGroup K'.complement x',
      e μ = μ' ∧ e ℓ = ℓ' := by
  obtain ⟨c, hc⟩ := h.exists_homeomorph_isPeripheralPair
  exact hp.exists_mulEquiv_of_homeomorph c ((hc x' μ' ℓ').1 hp')

/-- **The peripheral pair of a mirror image.**  Let `Φ` be a diffeomorphism of the 3-sphere that
reverses the orientation.  For every peripheral pair `(μ, ℓ)` of a knot `K` and every peripheral
pair `(μ', ℓ')` of the image knot `Φ ∘ K`, an isomorphism from the group of `K` to the group of
`Φ ∘ K` carries `μ` to the inverse of `μ'` and `ℓ` to `ℓ'`. -/
theorem IsPeripheralPair.exists_mulEquiv_mapDiffeo_of_reverses
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    {x' : (K.mapDiffeo Φ).complement} {μ' ℓ' : FundamentalGroup (K.mapDiffeo Φ).complement x'}
    (hp' : IsPeripheralPair (K.mapDiffeo Φ) μ' ℓ') :
    ∃ e : FundamentalGroup K.complement x ≃* FundamentalGroup (K.mapDiffeo Φ).complement x',
      e μ = μ'⁻¹ ∧ e ℓ = ℓ' := by
  have h := (isPeripheralPair_mapDiffeo_iff_of_reverses Φ hΦ μ' ℓ').1 hp'
  rw [← map_inv] at h
  exact hp.exists_mulEquiv_of_homeomorph (K.mapDiffeoComplementHomeomorph Φ) h

end GroupIsomorphism

end Knot
