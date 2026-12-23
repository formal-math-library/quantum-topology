/-
Contact forms and contact fields in plane coordinates of a slab.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville
import Canon.Lemmas.FurtherProofs.ContactClass.SlabChart

/-!
# Plane coordinates of a slab

In a slab chart a chart of the page gives coordinates in which the contact form is
`C dτ + a dx + b dy`.  The contact field of a function of `x` and `y` is its Hamiltonian field.

## Main definitions

* `ContactClass.IsSlabReading`: the coordinates.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.exists_isSlabReading`: they exist.
* `ContactClass.IsSlabReading.contactField_eq`: contact fields in the coordinates.
-/

open Set Filter Module Manifold3 FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C κ : ℝ}
  {τ : M → ℝ} {ψ : M → ℂ} {a b : ℂ → ℝ} {x₀ : M}

/-- Near the point `x₀` the functions `τ` and `ψ = x + i y` are coordinates in which the one-form
`α` is `C dτ + a dx + b dy` and its differential is `κ dx ∧ dy`. -/
structure IsSlabReading (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C κ : ℝ)
    (τ : M → ℝ) (ψ : M → ℂ) (a b : ℂ → ℝ) (x₀ : M) : Prop where
  /-- The first coordinate is smooth. -/
  contMDiffAt_fst : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ x
  /-- The second coordinate is smooth. -/
  contMDiffAt_snd : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ x
  /-- The form in the coordinates. -/
  apply_eq : ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 3) x,
    α x ![v] = C * mvfderiv (𝓡 3) τ x v +
      (a (ψ x) * (mvfderiv (𝓡 3) ψ x v).re + b (ψ x) * (mvfderiv (𝓡 3) ψ x v).im)
  /-- The differential of the form in the coordinates. -/
  extDeriv_eq : ∀ᶠ x in 𝓝 x₀, ∀ u v : TangentSpace (𝓡 3) x,
    Manifold.extDeriv (𝓡 3) α x ![u, v] =
      κ * ((mvfderiv (𝓡 3) ψ x u).re * (mvfderiv (𝓡 3) ψ x v).im -
        (mvfderiv (𝓡 3) ψ x u).im * (mvfderiv (𝓡 3) ψ x v).re)

/-- **Charts of the page give coordinates.** -/
theorem BandedPlane.IsSlabChart.exists_isSlabReading {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}
    (h : B.IsSlabChart lam α C W τ q) (hlam : Manifold.IsSmoothForm (𝓡 2) lam) (hx : x₀ ∈ W)
    {c : ℂ → Y} {z₀ : ℂ} (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z₀) (hq : c z₀ = q x₀)
    (hab : ∀ᶠ z in 𝓝 z₀, ∀ v : ℂ,
      lam (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = a z * v.re + b z * v.im)
    (hκ : ∀ᶠ z in 𝓝 z₀, ∀ u v : ℂ, Manifold.extDeriv (𝓡 2) lam (c z)
      ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] =
        κ * (u.re * v.im - u.im * v.re)) :
    ∃ ψ : M → ℂ, ψ x₀ = z₀ ∧ (∀ᶠ x in 𝓝 x₀, c (ψ x) = q x) ∧ IsSlabReading α C κ τ ψ a b x₀ := by
  have hW := h.isOpen.mem_nhds hx
  have hτ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ x := by
    filter_upwards [h.isOpen.eventually_mem hx] with x hx using
      h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hx)
  have hqs : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x := by
    filter_upwards [h.isOpen.eventually_mem hx] with x hx using
      h.contMDiffOn_snd.contMDiffAt (h.isOpen.mem_nhds hx)
  have hqc : Tendsto q (𝓝 x₀) (𝓝 (c z₀)) := hq ▸ hqs.self_of_nhds.continuousAt
  have hsrc : ∀ᶠ x in 𝓝 x₀, q x ∈ hc.localInverse.source :=
    hqc (hc.localInverse_open_source.mem_nhds hc.localInverse_mem_source)
  have hψ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (hc.localInverse ∘ q) x := by
    filter_upwards [hqs, hsrc] with x hx hs using
      (hc.localInverse_contMDiffOn.contMDiffAt (hc.localInverse_open_source.mem_nhds hs)).comp x hx
  have h0 : (hc.localInverse ∘ q) x₀ = z₀ := by
    rw [Function.comp_apply, ← hq, hc.localInverse_left_inv hc.localInverse_mem_target]
  have hcψ : ∀ᶠ x in 𝓝 x₀, c ((hc.localInverse ∘ q) x) = q x :=
    hsrc.mono fun x hx => hc.localInverse_right_inv hx
  have hψt : Tendsto (hc.localInverse ∘ q) (𝓝 x₀) (𝓝 z₀) := by
    have := hψ.self_of_nhds.continuousAt.tendsto
    rwa [h0] at this
  have hcs : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z := by
    obtain ⟨Φ, hΦ, hΦc⟩ := id hc
    filter_upwards [Φ.open_source.mem_nhds hΦ] with z hz using
      IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hz, hΦc⟩
  have hd : ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) (𝓡 2) q x v =
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c ((hc.localInverse ∘ q) x)
        (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (hc.localInverse ∘ q) x v)) := by
    filter_upwards [hcψ.eventually_nhds, hψ, hψt.eventually hcs] with x hx hψx hcx v
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      (EventuallyEq.mfderiv_eq hx)).symm.trans (mfderiv_comp_apply x
        (hcx.mdifferentiableAt (by simp)) (hψx.mdifferentiableAt (by simp)) v)
  have hpoint : ∀ {k : ℕ} (β : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin k]→L[ℝ] ℝ) {y y' : Y},
      y = y' → ∀ w : Fin k → EuclideanSpace ℝ (Fin 2), β y w = β y' w := by
    rintro k β y _ rfl w
    rfl
  refine ⟨hc.localInverse ∘ q, h0, hcψ, hτ, hψ, ?_, ?_⟩
  · filter_upwards [h.isOpen.eventually_mem hx, hψt.eventually hab, hcψ, hd] with x hxW hab hcx hd v
    rw [h.apply_eq x hxW v, hd v]
    exact congrArg _ ((hpoint lam hcx.symm _).trans (hab _))
  · filter_upwards [h.isOpen.eventually_mem hx, hψt.eventually hκ, hcψ, hd] with x hxW hκ hcx hd u v
    rw [h.extDeriv_apply hlam hxW u v, hd u, hd v]
    exact (hpoint _ hcx.symm _).trans (hκ _ _)

/-- **Coordinates in the disc and in the bands.** -/
theorem BandedPlane.IsLiouville.exists_isSlabReading {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}
    (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q) (hx : x₀ ∈ W) :
    (∃ ψ : M → ℂ, Complex.normSq (ψ x₀) < 9 / 2 ∧ (∀ᶠ x in 𝓝 x₀, B.disc (ψ x) = q x) ∧
      IsSlabReading α C 2 τ ψ (fun z => -z.im) (fun z => z.re) x₀) ∨
    ∃ i, ∃ ψ : M → ℂ, ψ x₀ ∈ band d ∧ -1 / 2 < Real.cos (2 * d * (ψ x₀).re) ∧
      (∀ᶠ x in 𝓝 x₀, B.strip i (ψ x) = q x) ∧
      IsSlabReading α C 1 τ ψ (fun z => 5 * saddleProfile z.im - z.im)
        (fun z => 5 * deriv saddleProfile z.im * z.re) x₀ := by
  rcases B.exists_eq_of_nonneg (hW.height_pos x₀ hx).le with ⟨ζ, hζ, h0⟩ | ⟨i, z, hz, hcos, h0⟩
  · have hev : ∀ᶠ w in 𝓝 ζ, Complex.normSq w < 9 / 2 :=
      (isOpen_lt Complex.continuous_normSq continuous_const).mem_nhds hζ
    obtain ⟨ψ, rfl, hψ, h⟩ := hW.exists_isSlabReading hB.isSmoothForm hx
      (B.isLocalDiffeomorphAt_disc ζ (by linarith)) h0 (a := fun z => -z.im) (b := fun z => z.re)
      (κ := 2) (hev.mono fun w hw v => (hB.apply_disc w hw.le v).trans (by ring))
      (hev.mono fun w hw u v => hB.extDeriv_disc hw u v)
    exact Or.inl ⟨ψ, hζ, hψ, h⟩
  · have hev : ∀ᶠ w in 𝓝 z, w ∈ band d ∧ -1 / 2 < Real.cos (2 * d * w.re) :=
      ((isOpen_band d).inter (isOpen_lt continuous_const (Real.continuous_cos.comp
        (continuous_const.mul Complex.continuous_re)))).mem_nhds ⟨hz, hcos⟩
    obtain ⟨ψ, rfl, hψ, h⟩ := hW.exists_isSlabReading hB.isSmoothForm hx
      (B.isLocalDiffeomorphAt_strip i z hz) h0 (a := fun z => 5 * saddleProfile z.im - z.im)
      (b := fun z => 5 * deriv saddleProfile z.im * z.re) (κ := 1)
      (hev.mono fun w hw v => hB.apply_strip i w hw.1 hw.2 v)
      (hev.mono fun w hw u v => (hB.extDeriv_strip i hw.1 hw.2 u v).trans (one_mul _).symm)
    exact Or.inr ⟨i, ψ, hz, hcos, hψ, h⟩

/-- Vectors on which the form vanishes are seen in the second coordinate. -/
theorem IsSlabReading.mvfderiv_ne_zero {o : Manifold.Orientation (𝓡 3) M}
    (h : IsSlabReading α C κ τ ψ a b x₀) (hα : IsContactForm o α) {v : TangentSpace (𝓡 3) x₀}
    (hv : α x₀ ![v] = 0) (h0 : v ≠ 0) : mvfderiv (𝓡 3) ψ x₀ v ≠ 0 := fun h1 =>
  h0 ((nondegenerate_of_isContactForm hα _).2 _ hv fun w _ => by
    rw [h.extDeriv_eq.self_of_nhds, h1]
    simp)

/-- **Contact fields in the coordinates.**  The contact field of a function of the second coordinate
is the Hamiltonian field of the function there. -/
theorem IsSlabReading.contactField_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (h : IsSlabReading α C κ τ ψ a b x₀) (hα : IsContactForm o α) {f m : M → ℝ}
    {e : (x : M) → TangentSpace (𝓡 3) x} (he : IsContactField α f m e) {F : ℂ → ℝ}
    (hF : ∀ᶠ z in 𝓝 (ψ x₀), DifferentiableAt ℝ F z) (hf : ∀ᶠ x in 𝓝 x₀, f x = F (ψ x)) :
    ∀ᶠ x in 𝓝 x₀, (∀ w : ℂ, κ * ((mvfderiv (𝓡 3) ψ x (e x)).re * w.im -
        (mvfderiv (𝓡 3) ψ x (e x)).im * w.re) = -fderiv ℝ F (ψ x) w) ∧
      C * mvfderiv (𝓡 3) τ x (e x) = F (ψ x) - (a (ψ x) * (mvfderiv (𝓡 3) ψ x (e x)).re +
        b (ψ x) * (mvfderiv (𝓡 3) ψ x (e x)).im) := by
  have hF' := h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually hF
  filter_upwards [h.contMDiffAt_snd, h.apply_eq, h.extDeriv_eq, hf.eventually_nhds, hF']
    with x hψ h1 h2 hf hF
  let L : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ × ℂ :=
    (GrayTrick.toLinear (E := EuclideanSpace ℝ (Fin 3)) (α x)).toLinearMap.prod
      (mvfderiv (𝓡 3) ψ x).toLinearMap
  have hL1 : ∀ u, (L u).1 = α x ![u] := fun u => GrayTrick.toLinear_apply _ _
  have hL2 : ∀ u, (L u).2 = mvfderiv (𝓡 3) ψ x u := fun u => rfl
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun u hu => by
    refine (nondegenerate_of_isContactForm hα x).2 u ((hL1 u).symm.trans (congrArg Prod.fst hu))
      fun w _ => ?_
    rw [h2, ← hL2 u, hu]
    simp
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).trans (by simp))).1 hL
  have hd : ∀ w : TangentSpace (𝓡 3) x, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w) =
      fderiv ℝ F (ψ x) (mvfderiv (𝓡 3) ψ x w) := fun w =>
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) (EventuallyEq.mfderiv_eq hf)).trans
      ((mfderiv_comp_apply x hF.mdifferentiableAt (hψ.mdifferentiableAt (by simp)) w).trans
        (congrArg (fun L : ℂ →L[ℝ] ℝ => L (mvfderiv (𝓡 3) ψ x w)) mfderiv_eq_fderiv))
  refine ⟨fun w => ?_, eq_sub_of_add_eq ((h1 (e x)).symm.trans ((he.apply_eq x).trans
    hf.self_of_nhds))⟩
  obtain ⟨u, hu⟩ := hLs (0, w)
  have h3 := he.extDeriv_add x u
  rw [h2, hd, ← hL1, ← hL2 u, hu, mul_zero] at h3
  exact eq_neg_of_add_eq_zero_left h3

end ContactClass
