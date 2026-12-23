/-
General position of topological circles on a surface relative to a closed set they cross.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.SmoothCircles
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff

/-!
# General position relative to a closed set

Disjoint topological circles on a surface meet a closed set in points near which they are lines of
bands that cross the other lines, the given circles, there.  An isotopy that fixes the closed set
carries them to smooth circles that cross the given circles transversally.

## Main results

* `FurtherProofs.ContactClass.im_conj_velocity_ne_zero_of_lines`: lines of a band cross.
* `FurtherProofs.ContactClass.exists_transverse_circles_rel`: the isotopy.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer
open Isotopy (IsBand AmbientIsotopy)
open scoped Manifold ContDiff Real ComplexConjugate unitInterval

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- A smooth circle through a point of a band, read in the band. -/
theorem exists_band_velocity (hG : IsBand G) {a : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) {p : ℝ × ℝ} (hp : |p.2| < 1) {u : Circle}
    (hu : a u = G p) : ∃ (Q : ℝ → ℝ × ℝ) (x : ℝ) (v : ℝ × ℝ), HasDerivAt Q v x ∧ Q x = p ∧
      (∀ᶠ y in 𝓝 x, G (Q y) ∈ range a) ∧ v ≠ 0 ∧
      velocity a u = Isotopy.bandDeriv G p v := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective u
  have hsm := ha.contMDiff.comp contMDiff_circleExp
  obtain ⟨Q, hQ, hQx, hev, -⟩ :=
    hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hsm hp hu.symm
  have hd := (hQ.differentiableAt (by simp)).hasDerivAt
  have hv := hG.velocity_eq (hsm.of_le (by simp)) hd hev
  refine ⟨Q, x, _, hd, hQx, hev.mono fun y hy => ⟨_, hy⟩, fun h0 => ?_,
    hQx ▸ hv⟩
  refine (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => a) (fun _ => ha)
    fun i j hij => absurd (Subsingleton.elim i j) hij).velocity_ne_zero 0 (Circle.exp x) ?_
  rw [hv, h0, map_zero]

/-- **The lines of a band cross transversally.** -/
theorem im_conj_velocity_ne_zero_of_lines (hG : IsBand G) {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {p : ℝ × ℝ} (hp : |p.2| < 1)
    (hap : ∀ᶠ q in 𝓝 p, G q ∈ range a → q.1 = p.1) (hbp : ∀ᶠ q in 𝓝 p, G q ∈ range b → q.2 = p.2)
    {u v : Circle} (hu : a u = G p) (hv : b v = G p) :
    (conj (velocity a u) * velocity b v).im ≠ 0 := by
  obtain ⟨Q, x, v₁, hQ, hQx, hev, h₁, hv₁⟩ := exists_band_velocity hG ha hp hu
  obtain ⟨R, y, v₂, hR, hRy, hev', h₂, hv₂⟩ := exists_band_velocity hG hb hp hv
  have h₁' : v₁.1 = 0 := (hasFDerivAt_fst.comp_hasDerivAt x hQ).unique
    ((hasDerivAt_const x p.1).congr_of_eventuallyEq (by
      filter_upwards [hev, hQ.continuousAt.eventually (hQx.symm ▸ hap)] with z hz hz'
      exact (hz' hz).trans (congrArg Prod.fst hQx)))
  have h₂' : v₂.2 = 0 := (hasFDerivAt_snd.comp_hasDerivAt y hR).unique
    ((hasDerivAt_const y p.2).congr_of_eventuallyEq (by
      filter_upwards [hev', hR.continuousAt.eventually (hRy.symm ▸ hbp)] with z hz hz'
      exact (hz' hz).trans (congrArg Prod.snd hRy)))
  rw [hv₁, hv₂]
  refine hG.im_conj_mul_ne_zero hp ?_
  rw [h₁', zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero (fun h => h₁ (Prod.ext h₁' h)) fun h => h₂ (Prod.ext h h₂')

/-- **General position relative to a closed set.**  The circles `a i` meet `K` at most in `G i 0`,
near which they are the first line of the band `G i`, and the circles `b j` that pass there the
second. -/
theorem exists_transverse_circles_rel [CompactSpace S] {n m : ℕ}
    {a : Fin n → Circle → S} (ha : ∀ i, IsEmbedding (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {b : Fin m → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {K : Set S} (hK : IsClosed K)
    {G : Fin n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i)) (hKa : ∀ i, K ∩ range (a i) ⊆ {G i 0})
    (hGa : ∀ i, ∀ᶠ p in 𝓝 0, G i p ∈ (⋃ k, range (a k)) ↔ p.1 = 0)
    (hGb : ∀ i j, G i 0 ∈ range (b j) → ∀ᶠ p in 𝓝 0, G i p ∈ range (b j) → p.2 = 0) :
    ∃ (e : I → S ≃ₜ S) (c : Fin n → Circle → S), Continuous (fun p : I × S => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ t, ∀ x ∈ K, e t x = x) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      (∀ i, range (c i) = e 1 '' range (a i)) ∧
      ∀ i j u v, c i u = b j v → (conj (velocity (c i) u) * velocity (b j) v).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨T, c, hT, hT0, hTK, hTP, hc, hcr⟩ := exists_isotopy_smooth_circles_rel ha had
    (P := range fun i => G i 0) hK (finite_range _)
    (fun x ⟨hxK, hx⟩ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨i, (hKa i ⟨hxK, hi⟩).symm⟩)
    (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨Ψ, hΨ, hΨG⟩ := (hG i).isLocalDiffeomorphAt 0 (by simp)
      let D := ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
        Complex.equivRealProdCLM.symm).toDiffeomorph
      have hs : G i 0 ∈ Ψ.target := hΨG hΨ ▸ Ψ.map_source hΨ
      refine ⟨Ψ.symm.trans D.toPartialDiffeomorph, ⟨hs, mem_univ _⟩, ?_⟩
      have h0 : Ψ.symm (G i 0) = 0 := by
        rw [hΨG hΨ]
        exact Ψ.left_inv hΨ
      have ht : Tendsto Ψ.symm (𝓝 (G i 0)) (𝓝 0) := by
        have h := Ψ.toOpenPartialHomeomorph.continuousAt_symm hs
        rwa [ContinuousAt, show Ψ.toOpenPartialHomeomorph.symm (G i 0) = 0 from h0] at h
      filter_upwards [ht.eventually (hGa i), Ψ.open_target.mem_nhds hs] with y hy hyt
      have e : G i (Ψ.symm y) = y := (hΨG (Ψ.map_target hyt)).trans (Ψ.right_inv hyt)
      rw [e] at hy
      refine hy.trans ?_
      show _ ↔ (D (Ψ.symm y)).im = 0
      simp [D])
  have hKc : ∀ i u, c i u ∈ K → c i u = G i 0 := fun i u hu => by
    obtain ⟨x, hx, hxu⟩ := (hcr i).subset (mem_range_self u)
    have hxK : x = c i u := (T 1).injective (hxu.trans (hTK 1 _ hu).symm)
    exact hxu.symm.trans ((hTK 1 x (hxK ▸ hu)).trans (hKa i ⟨hxK ▸ hu, hx⟩))
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    simp only [hcr]
    exact (disjoint_image_iff (T 1).injective).2 (had hij)
  have hswap : ∀ v w : ℂ, (conj v * w).im ≠ 0 → (conj w * v).im ≠ 0 := fun v w h h' => h (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h' ⊢
    linarith)
  obtain ⟨L, -, hLK, Φ, hΦ⟩ := Sutured.exists_transversalIsotopy_off hb hc hcd hK
    fun j i v u e hmem => by
      have hu := hKc i u (e ▸ hmem)
      refine hswap _ _ (im_conj_velocity_ne_zero_of_lines (hG i) (hc i) (hb j) (p := 0) (by simp)
        ?_ (hGb i j ⟨v, e.trans hu⟩) hu (e.trans hu))
      filter_upwards [hGa i, (hG i).contMDiff.continuous.continuousAt.eventually
        (hTP _ (mem_range_self i))] with q hq hTq hqc
      obtain ⟨x, hx, hxq⟩ := (hcr i).subset hqc
      exact hq.1 (mem_iUnion.2 ⟨i, (T 1).injective (hxq.trans (hTq 1).symm) ▸ hx⟩)
  have hK' : K ⊆ Lᶜ := fun x hx hL => disjoint_left.1 hLK hL hx
  refine ⟨fun t => (T t).trans (Φ.map t).toHomeomorph, fun i => Φ.map 1 ∘ c i, ?_, fun x => ?_,
    fun t x hx => ?_, fun i => (hc i).diffeomorph_comp (Φ.map 1), fun i => ?_,
    fun i j u v e => hswap _ _ (hΦ j i v u e.symm)⟩
  · exact Φ.contMDiff_map.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk hT)
  · show Φ.map ((0 : I) : ℝ) (T 0 x) = x
    rw [hT0, Set.Icc.coe_zero, Φ.map_zero]
  · exact (congrArg _ (hTK t x hx)).trans (Φ.map_eq_self t x (hK' hx))
  · show _ = (fun x => Φ.map ((1 : I) : ℝ) (T 1 x)) '' range (a i)
    rw [Set.Icc.coe_one, range_comp, hcr, image_image]

end FurtherProofs.ContactClass

end
