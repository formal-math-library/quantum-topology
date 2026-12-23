/-
Isotopy extension for framed links: a diffeomorphism of the ambient manifold that carries curves
and normal fields exactly.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Manifold.Orientation.Sphere

/-!
# Isotopy extension for framed links

Let `j : ℝ³ → M` be an injective smooth immersion into a Hausdorff three-manifold without
boundary.  An isotopy of framed links in `ℝ³` sweeps out, for a small width, an isotopy of bands
in `M`, which `Skein.isotopyCarries_family` extends to a compactly supported diffeotopy of `M`
that respects the parameters of the bands.  Its last stage therefore carries each component to
the corresponding one with its velocity, and the normal field to the normal field.

## Main results

* `Knot.FramedLink.exists_bandFamily_of_isSmoothFamily`: the isotopy of bands in `M`.
* `Knot.FramedLink.IsotopicB.exists_diffeomorph`: the diffeomorphism of `M`.
* `Knot.FramedLink.IsotopicB.exists_diffeomorph_sphere`: the case of the 3-sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  -- maps whose determinants have the same sign carry the same orientations
  have hsign : ∀ (y : M) (A D : E →L[ℝ] E), Function.Bijective A → Function.Bijective D →
      0 < A.det * D.det →
      CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun y) A →
      CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun y) D := by
    intro y A D hA hD hAD h
    let eA : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (A : E →ₗ[ℝ] E) hA
    let eD : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) hD
    let C : E ≃ₗ[ℝ] E := eD.symm.trans eA
    have hC : ∀ v, C (D v) = A v := fun v => congrArg A (eD.symm_apply_apply v)
    have hdet : LinearMap.det (C : E →ₗ[ℝ] E) * D.det = A.det := by
      have h1 : (C : E →ₗ[ℝ] E) ∘ₗ (D : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E) := LinearMap.ext hC
      change LinearMap.det (C : E →ₗ[ℝ] E) * LinearMap.det (D : E →ₗ[ℝ] E) =
        LinearMap.det (A : E →ₗ[ℝ] E)
      rw [← LinearMap.det_comp, h1]
    have hpos : 0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
      rw [← hdet] at hAD
      by_contra hn
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_self_nonneg D.det)]
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C
      (by rw [_root_.Orientation.map_refl]; rfl)
      (by
        refine (_root_.Orientation.map_eq_iff_det_pos _ C ?_).2 hpos
        simp) h (fun v => (hC v).symm)
  have hsymm : ∀ (B : E ≃ₗ[ℝ] E) (a b : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) B a = b →
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) B.symm b = a := by
    intro B a b hab
    rw [← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 hab.symm
  have hlocal : ∀ t₁, ∀ᶠ t in 𝓝 t₁,
      (o.PreservesAt o (f t₁) x₀ ↔ o.PreservesAt o (f t) x₀) := by
    intro t₁
    let L : ℝ → E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₁
    have hL : ContinuousAt L t₁ :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₁) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) t₁ := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₁ := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf t₁).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f t₁ x₀ ∈ (chartAt H (f t₁ x₀)).source := mem_chart_source H (f t₁ x₀)
    have h5 : ∀ᶠ t in 𝓝 t₁, f t x₀ ∈ (chartAt H (f t₁ x₀)).source :=
      hc.eventually ((chartAt H (f t₁ x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o.locally_const (f t₁ x₀))
    have hQ : ∀ᶠ t in 𝓝 t₁, Function.Bijective (L t) ∧
        (CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₁ x₀)) (L t) ↔
          o.PreservesAt o (f t) x₀) := by
      filter_upwards [h5, h7] with t ht5 ht7
      obtain ⟨B', hB', hB'o⟩ := ht7
      have hDx : ∀ v, inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I (f t) x₀) t₁ t ((LinearEquiv.refl ℝ E) v) =
          B' (mfderiv I I (f t) x₀ v) := by
        intro v
        have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀)
          (fun t => f t x₀) (fun t => mfderiv I I (f t) x₀) (x₀ := t₁) (x := t) hx₀ ht5
        have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
        have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
            (fun t => mfderiv I I (f t) x₀) t₁ t v =
            tangentCoordChange I (f t x₀) (f t₁ x₀) (f t x₀)
              (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
          congrArg (fun K : E →L[ℝ] E => K v) key
        rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I (f t) x₀ v)]
        exact congrArg (fun u => tangentCoordChange I (f t x₀) (f t₁ x₀) (f t x₀)
          (mfderiv I I (f t) x₀ u)) h8
      have hDL : ∀ v : E, L t v = B' (mfderiv I I (f t) x₀ v) := hDx
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · have hfun : (L t : E → E) = fun v => B' (mfderiv I I (f t) x₀ v) := funext hDL
        rw [hfun]
        exact B'.bijective.comp (hbij t)
      · exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'
          (by rw [_root_.Orientation.map_refl]; rfl) hB'o h hDx
      · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t x₀))
            (mfderiv I I (f t) x₀) := h
        refine CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'.symm
          (by rw [_root_.Orientation.map_refl]; rfl) ?_ h' (fun v =>
            ((congrArg B'.symm (hDL v)).trans (B'.symm_apply_apply _)).symm)
        exact hsymm B' _ _ hB'o
    have hQ₁ := hQ.self_of_nhds
    have hne : (L t₁).det ≠ 0 := by
      let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (L t₁ : E →ₗ[ℝ] E) hQ₁.1
      have h1 : (e : E →ₗ[ℝ] E) = (L t₁ : E →ₗ[ℝ] E) := LinearMap.ext fun _ => rfl
      have h2 := LinearEquiv.isUnit_det' e
      rw [h1] at h2
      exact h2.ne_zero
    have hdet : ∀ᶠ t in 𝓝 t₁, 0 < (L t₁).det * (L t).det := by
      have h1 : ContinuousAt (fun t => (L t).det) t₁ :=
        ContinuousAt.comp (g := fun A : E →L[ℝ] E => A.det) (f := L)
          ContinuousLinearMap.continuous_det.continuousAt hL
      have h2 : ContinuousAt (fun t => (L t₁).det * (L t).det) t₁ := continuousAt_const.mul h1
      exact h2.eventually (lt_mem_nhds (mul_self_pos.2 hne))
    filter_upwards [hQ, hdet] with t ht hp
    exact ⟨fun h => ht.2.1 (hsign _ _ _ hQ₁.1 ht.1 hp (hQ₁.2.2 h)),
      fun h => hQ₁.2.1 (hsign _ _ _ ht.1 hQ₁.1 (by rw [mul_comm]; exact hp) (ht.2.2 h))⟩
  exact ((isPreconnected_univ (α := ℝ)).induction₂
    (fun a b => o.PreservesAt o (f a) x₀ ↔ o.PreservesAt o (f b) x₀)
    (fun t₁ _ => (hlocal t₁).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (Set.mem_univ t₀) (Set.mem_univ t)).1 h₀

end Manifold

namespace Knot

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}
  {j : EuclideanSpace ℝ (Fin 3) → M}

/-- A smooth family of framed links of `ℝ³`, followed by an injective immersion into `M`, gives
for some width `δ` a smooth family of bands of `M`. -/
theorem exists_bandFamily_of_isSmoothFamily (hj : ContMDiff (𝓡 3) I ∞ j)
    (hinj : Function.Injective j) (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) I j x))
    {G : ℝ → FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2)
    (hv : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ =>
        j ((G p.1).toFun i p.2.1 + (δ * p.2.2) • (G p.1).framing i p.2.1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTwistedBandFamily I fun (i : Fin n) (q : ℝ × ℝ) =>
        j ((G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1) := by
  obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u => (G u).toFun) (v := fun u => (G u).framing) Real.two_pi_pos
    (fun i => (hc i).of_le (by simp)) (fun i => (hv i).of_le (by simp))
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ i k s t h => (G u).toLink.injective h)
    (fun u _ i t => (G u).linearIndependent_deriv_framing i t)
  refine ⟨δ, hδ, fun i => ?_, fun u hu => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (G p.1).toFun i p.2.1 + (δ * p.2.2) • (G p.1).framing i p.2.1 :=
      ((hc i).comp (contDiff_fst.prodMk contDiff_snd.fst)).add
        ((contDiff_const.mul contDiff_snd.snd).smul
          ((hv i).comp (contDiff_fst.prodMk contDiff_snd.fst)))
    exact hj.comp h.contMDiff
  obtain ⟨hsep, hind⟩ := hband u hu
  have hci : ∀ i, ContDiff ℝ ∞ ((G u).toFun i) := fun i =>
    (hc i).comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1 := fun i =>
    ((hci i).comp contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).smul (((G u).contDiff_framing i).comp contDiff_fst))
  have hsmall : ∀ s ∈ Icc (-1 : ℝ) 1, |δ * s| ≤ δ := fun s hs => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨hs.1, hs.2⟩)
  refine ⟨fun i => hj.comp (hb i).contMDiff, fun i => Or.inl fun s a => ?_,
    fun i t s hs => ?_, ?_, fun i s a _ => BoundarylessManifold.isInteriorPoint⟩
  · change j ((G u).toFun i (s + 2 * Real.pi) + _ • (G u).framing i (s + 2 * Real.pi)) = _
    rw [(G u).toLink.periodic i s, (G u).periodic_framing i s]
  · have hd : HasFDerivAt (fun q : ℝ × ℝ =>
        (G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (deriv ((G u).toFun i) t + (δ * s) • deriv ((G u).framing i) t) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (δ • (G u).framing i t)) (t, s) := by
      have h1 := ((((hci i).differentiable (by simp)) t).hasDerivAt.hasFDerivAt).comp (t, s)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, s)))
      have h2 := (((((G u).contDiff_framing i).differentiable (by simp)) t).hasDerivAt.hasFDerivAt
        ).comp (t, s) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, s)))
      refine (h1.add (((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, s))).const_mul δ).smul h2))
        |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      simp [smul_smul]
      module
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (j ∘ fun q : ℝ × ℝ => (G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1) (t, s))
    rw [mfderiv_comp (t, s) (hj.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hd.fderiv]
    refine (himm _).comp fun x y hxy => ?_
    have hli := hind i t (δ * s) (hsmall s hs)
    have hz : (x.1 - y.1) • (deriv ((G u).toFun i) t + (δ * s) • deriv ((G u).framing i) t) +
        ((x.2 - y.2) * δ) • (G u).framing i t = 0 := by
      have hxy' : x.1 • (deriv ((G u).toFun i) t + (δ * s) • deriv ((G u).framing i) t) +
            x.2 • δ • (G u).framing i t =
          y.1 • (deriv ((G u).toFun i) t + (δ * s) • deriv ((G u).framing i) t) +
            y.2 • δ • (G u).framing i t := hxy
      rw [← sub_eq_zero.2 hxy']
      module
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ hz
    exact Prod.ext (sub_eq_zero.1 h1)
      (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hδ.ne'))
  · rintro ⟨i, t, s⟩ ⟨ht, hs⟩ ⟨i', t', s'⟩ ⟨ht', hs'⟩ he
    obtain ⟨rfl, he', k, hk⟩ := hsep i i' t t' (δ * s) (δ * s') (hsmall s hs) (hsmall s' hs')
      (hinj he)
    obtain rfl : s = s' := mul_left_cancel₀ hδ.ne' he'
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2, ht'.1]
      have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [ht'.2, ht.1]
      have h3 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      have h4 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
      norm_cast at h3 h4
      omega
    simp only [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    simp [hk]

variable [FiniteDimensional ℝ E]

/-- **Isotopy extension for framed links.**  Let `j` be an injective immersion of `ℝ³` into the
three-manifold `M`.  Isotopic framed links of `ℝ³` are carried to each other in `M` by a
diffeomorphism isotopic to the identity, which preserves every orientation: it respects the
parametrisations, so the velocities, and it carries the one normal field to the other. -/
theorem IsotopicB.exists_diffeomorph (hE : Module.finrank ℝ E = 3)
    (hj : ContMDiff (𝓡 3) I ∞ j) (hinj : Function.Injective j)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) I j x))
    {L L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o g) ∧
      ∀ i t, g (j (L.toFun i t)) = j (L'.toFun i t) ∧
        tangentMap I I g (tangentMap (𝓡 3) I j ⟨L.toFun i t, deriv (L.toFun i) t⟩) =
          tangentMap (𝓡 3) I j ⟨L'.toFun i t, deriv (L'.toFun i) t⟩ ∧
        tangentMap I I g (tangentMap (𝓡 3) I j ⟨L.toFun i t, L.framing i t⟩) =
          tangentMap (𝓡 3) I j ⟨L'.toFun i t, L'.framing i t⟩ := by
  obtain ⟨G, hc, hv, rfl, rfl⟩ := h
  obtain ⟨δ, hδ, hsm, hband⟩ := exists_bandFamily_of_isSmoothFamily hj hinj himm hc hv
  obtain ⟨Φ, hΦ1, hΦ0, -, hΦA⟩ := Skein.isotopyCarries_family (I := I) hE
    (G := fun u i q => j ((G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1)) hsm hband
  -- the stages of the diffeotopy
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (hΦ1 (t, x)) rfl
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x => by
    refine Prod.ext ?_ rfl
    have := hΦ1 (Φ.symm (t, x))
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have hmk : ∀ t : ℝ, ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => (t, x) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := fun x => (Φ (t, x)).2
      invFun := fun x => (Φ.symm (t, x)).2
      left_inv := fun x => by
        change (Φ.symm (t, (Φ (t, x)).2)).2 = x
        rw [← key t x, Φ.symm_apply_apply]
      right_inv := fun x => by
        change (Φ (t, (Φ.symm (t, x)).2)).2 = x
        rw [← key' t x, Φ.apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (hmk t))
      contMDiff_invFun := contMDiff_snd.comp (Φ.symm.contMDiff.comp (hmk t)) }
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2 :=
    contMDiff_snd.comp Φ.contMDiff
  refine ⟨ψ 1, fun o p => ?_, fun i t => ?_⟩
  · have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine Manifold.Orientation.PreservesAt.of_family (f := fun s => ψ s) (t₀ := 0)
      (fun s => (hψ.of_le (by simp)).contMDiffAt)
      (fun s => ((ψ s).mfderivToContinuousLinearEquiv (by simp) p).bijective) ?_ 1
    rw [show ψ 0 = Diffeomorph.refl I M ∞ from
      Diffeomorph.ext fun x => congrArg Prod.snd (hΦ0 x)]
    exact Manifold.Orientation.preserves_diffeomorph_refl _ p
  have hA : ∀ (s : ℝ) (a : ℝ), |a| ≤ δ →
      ψ 1 (j ((G 0).toFun i s + a • (G 0).framing i s)) =
        j ((G 1).toFun i s + a • (G 1).framing i s) := fun s a ha => by
    have hmem : |(a / δ)| ≤ 1 := by rwa [abs_div, abs_of_pos hδ, div_le_one hδ]
    have := congrArg Prod.snd (hΦA (i, s, a / δ) hmem)
    simp only [mul_div_cancel₀ a hδ.ne'] at this
    exact this
  have hA0 : ∀ s, ψ 1 (j ((G 0).toFun i s)) = j ((G 1).toFun i s) := fun s => by
    simpa using hA s 0 (by simpa using hδ.le)
  -- the differentials on a curve through a point of the band
  have hcurve : ∀ (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (w w' : EuclideanSpace ℝ (Fin 3))
      (s₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)), γ s₀ = x → γ' s₀ = y →
      HasDerivAt γ w s₀ → HasDerivAt γ' w' s₀ →
      (fun s => ψ 1 (j (γ s))) =ᶠ[𝓝 s₀] (fun s => j (γ' s)) →
      tangentMap I I (ψ 1) (tangentMap (𝓡 3) I j ⟨x, w⟩) =
        tangentMap (𝓡 3) I j ⟨y, w'⟩ := fun γ γ' w w' s₀ x y hx hy hγ hγ' he => by
    subst hx hy
    have hjd : ∀ x, MDifferentiableAt (𝓡 3) I j x := fun x => hj.mdifferentiableAt (by simp)
    have hgd : ∀ x, MDifferentiableAt I I (ψ 1) x := fun x =>
      (ψ 1).contMDiff.mdifferentiableAt (by simp)
    have hw : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s₀ (1 : ℝ) = w := by
      rw [hγ.hasFDerivAt.hasMFDerivAt.mfderiv]
      exact one_smul ℝ w
    have hw' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' s₀ (1 : ℝ) = w' := by
      rw [hγ'.hasFDerivAt.hasMFDerivAt.mfderiv]
      exact one_smul ℝ w'
    have hd := hγ.differentiableAt.mdifferentiableAt
    have e : (⟨ψ 1 (j (γ s₀)), mfderiv 𝓘(ℝ, ℝ) I (fun s => ψ 1 (j (γ s))) s₀ (1 : ℝ)⟩ :
        TangentBundle I M) = ⟨j (γ' s₀), mfderiv 𝓘(ℝ, ℝ) I (fun s => j (γ' s)) s₀ (1 : ℝ)⟩ := by
      rw [he.mfderiv_eq]
      exact congrArg (fun z => (⟨z, mfderiv 𝓘(ℝ, ℝ) I (fun s => j (γ' s)) s₀ (1 : ℝ)⟩ :
        TangentBundle I M)) he.eq_of_nhds
    rw [show (fun s => ψ 1 (j (γ s))) = ψ 1 ∘ (j ∘ γ) from rfl,
      show (fun s => j (γ' s)) = j ∘ γ' from rfl,
      mfderiv_comp s₀ (hgd _) ((hjd _).comp s₀ hd),
      mfderiv_comp s₀ (hjd _) hd,
      mfderiv_comp s₀ (hjd _) hγ'.differentiableAt.mdifferentiableAt] at e
    rw [← hw, ← hw']
    exact e
  refine ⟨hA0 t, hcurve _ _ _ _ t _ _ rfl rfl
    ((((G 0).toLink.contDiff i).differentiable (by simp) t).hasDerivAt)
    ((((G 1).toLink.contDiff i).differentiable (by simp) t).hasDerivAt)
    (Eventually.of_forall hA0), ?_⟩
  have hline : ∀ u : ℝ, HasDerivAt
      (fun a : ℝ => (G u).toFun i t + a • (G u).framing i t) ((G u).framing i t) 0 := fun u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((G u).framing i t)).const_add
      ((G u).toFun i t)
  refine hcurve _ _ _ _ 0 _ _ ?_ ?_ (hline 0) (hline 1) ?_
  · simp
  · simp
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with a ha
    exact hA t a (by simpa [Real.dist_eq] using ha)

/-- **Isotopy extension for framed links in the 3-sphere.**  If framed links of `ℝ³` are
isotopic, an orientation preserving diffeomorphism of the 3-sphere carries the image of the one
under inverse stereographic projection to the image of the other, with velocities and normal
fields. -/
theorem IsotopicB.exists_diffeomorph_sphere {L L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') :
    ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ i t, g (stereoInv (L.toFun i t)) = stereoInv (L'.toFun i t) ∧
        tangentMap (𝓡 3) (𝓡 3) g
            (tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨L.toFun i t, deriv (L.toFun i) t⟩) =
          tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨L'.toFun i t, deriv (L'.toFun i) t⟩ ∧
        tangentMap (𝓡 3) (𝓡 3) g
            (tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨L.toFun i t, L.framing i t⟩) =
          tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨L'.toFun i t, L'.framing i t⟩ := by
  obtain ⟨g, hg, hmap⟩ := h.exists_diffeomorph (finrank_euclideanSpace_fin)
    contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective
  exact ⟨g, hg _, hmap⟩

end FramedLink

end Knot
