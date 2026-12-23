/-
Thin bands about a circle that is a graph in band coordinates of the surface.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceJumps

/-!
# Bands in band coordinates

Let the circle of a band of a lower flow be a graph in band coordinates of the surface.  Thin
parts of the band then lift to the coordinates: the angle of the coordinates changes by one period
over a turn of the band, the height over the graph has the sign of the side times a fixed sign,
and the carried velocity stays on one side of the vertical vector.

## Main definitions

* `FloerAnalysis.SpinClass.bandVel`: a vector of the coordinates at the surface, in a
  trivialisation.

## Main results

* `FloerAnalysis.SpinClass.exists_bandSign`: the side of the field in band coordinates.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_graph_coordinates`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function ComplexConjugate PoleDegree FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  (ι : S → M) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (Γ : ℝ × ℝ → S)

/-- The image of a vector of band coordinates. -/
def bandVel (p v : ℝ × ℝ) : ℝ × ℂ :=
  L (ι (Γ p)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (Γ p) (bandDeriv Γ p v))

/-- In its own chart a vector of the surface is itself. -/
theorem chartVel_self [IsManifold (𝓡 3) ∞ M] [RiemannSurface S]
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (q : S) (v : ℂ) :
    chartVel ι L (chartAt ℂ q) (chartAt ℂ q q) v =
      L (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q v) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ q
  have hu : φ q ∈ φ.target := mem_chart_target ℂ q
  have hq : φ.symm (φ q) = q := φ.left_inv (mem_chart_source ℂ q)
  have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) (φ q) v =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q v := by
    simp only [mfderiv, writtenInExtChartAt, mfld_simps]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) (φ q) :=
      ((hι _).mdifferentiableAt (by simp)).comp _
        ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) q).mdifferentiableAt_symm hu)
    simp only [hd, (hι q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0), hq]
    rfl
  exact (congrArg (fun p => L p (show R3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u))
    (φ q) v)) (congrArg ι hq)).trans (congrArg (L (ι q)) h1)

omit [TopologicalSpace M] [ChartedSpace R3 M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Two vectors of the plane under a linear map. -/
theorem triple_linearMap (N : ℝ × ℂ) (K : ℝ × ℝ →ₗ[ℝ] ℝ × ℂ) (u v : ℝ × ℝ) :
    triple N (K u) (K v) = (u.1 * v.2 - u.2 * v.1) * triple N (K (1, 0)) (K (0, 1)) := by
  have e : ∀ x : ℝ × ℝ, K x = x.1 • K (1, 0) + x.2 • K (0, 1) := fun x => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [e u, e v]
  simp [triple]
  ring

/-- The image of band coordinates as a linear map. -/
def bandVelMap (p : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℂ :=
  (L (ι (Γ p))).comp
    ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (Γ p)).toLinearMap.comp (bandDeriv Γ p).toLinearMap)

theorem bandVelMap_apply (p v : ℝ × ℝ) : bandVelMap ι L Γ p v = bandVel ι L Γ p v := rfl

variable [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] {ι L Γ}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)

include hι

/-- The determinant of a field and two vectors of band coordinates. -/
theorem triple_bandVel (w : ∀ q : M, TangentSpace (𝓡 3) q) (p u v : ℝ × ℝ) :
    triple (L (ι (Γ p)) (w (ι (Γ p)))) (bandVel ι L Γ p u) (bandVel ι L Γ p v) =
      (conj (bandDeriv Γ p u) * bandDeriv Γ p v).im *
        surfaceTriple ι L w (chartAt ℂ (Γ p)) (chartAt ℂ (Γ p) (Γ p)) := by
  set φ := chartAt ℂ (Γ p)
  set K : ℂ →ₗ[ℝ] ℝ × ℂ :=
    (L (ι (Γ p))).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (Γ p)).toLinearMap
  have hc : ∀ c, K c = chartVel ι L φ (φ (Γ p)) c := fun c => (chartVel_self ι L hι (Γ p) c).symm
  rw [show bandVel ι L Γ p u = K (bandDeriv Γ p u) from rfl,
    show bandVel ι L Γ p v = K (bandDeriv Γ p v) from rfl, triple_change, hc, hc, surfaceTriple,
    φ.left_inv (mem_chart_source ℂ _)]

variable (hΓ : IsBand Γ)

include hLc hΓ

/-- The image of a vector of band coordinates is continuous. -/
theorem continuous_bandVel : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => bandVel ι L Γ q.1 q.2 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (ι ∘ Γ) := hι.comp hΓ.contMDiff
  have hvec : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm q :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous
  refine (hLc.comp ((hc.continuous_tangentMap (by simp)).comp hvec)).congr fun q => ?_
  show L (ι (Γ q.1)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ι ∘ Γ) q.1 q.2) = _
  rw [mfderiv_comp q.1 ((hι _).mdifferentiableAt (by simp))
    (hΓ.contMDiff.mdifferentiableAt (by simp))]
  rfl

variable (hLi : ∀ q, Injective (L q))

/-- **The side of the field in band coordinates.** -/
theorem exists_bandSign {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hwc : Continuous fun p => L (ι p) (w (ι p))) {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u) :
    ∃ ξ : ℤ, (ξ = 1 ∨ ξ = -1) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p)))) (bandVel ι L Γ p (1, 0))
        (bandVel ι L Γ p (0, 1)) := by
  set N : ℝ × ℝ → ℝ := fun p => triple (L (ι (Γ p)) (w (ι (Γ p)))) (bandVel ι L Γ p (1, 0))
    (bandVel ι L Γ p (0, 1))
  have hN : Continuous N := by
    have h1 : Continuous fun p => L (ι (Γ p)) (w (ι (Γ p))) := hwc.comp hΓ.contMDiff.continuous
    have h2 : ∀ v : ℝ × ℝ, Continuous fun p => bandVel ι L Γ p v := fun v =>
      (continuous_bandVel hι hLc hΓ).comp (continuous_id.prodMk continuous_const)
    have ht : Continuous fun q : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) => triple q.1 q.2.1 q.2.2 := by
      unfold triple
      fun_prop
    exact ht.comp (h1.prodMk ((h2 _).prodMk (h2 _)))
  have hne : ∀ p : ℝ × ℝ, |p.2| < 1 → N p ≠ 0 := fun p hp e => by
    simp only [N] at e
    rw [triple_bandVel hι] at e
    rcases mul_eq_zero.1 e with e | e
    · exact signedArea_unit_ne_zero (hΓ.bandDeriv_injective hp) (by
        simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm, mul_comm] using e)
    · exact (hsign _ _ (mem_chart_target ℂ (Γ p))).ne' (by rw [e, mul_zero])
  have hpc : IsPreconnected {p : ℝ × ℝ | |p.2| < 1} := by
    rw [show {p : ℝ × ℝ | |p.2| < 1} = univ ×ˢ Ioo (-1 : ℝ) 1 by ext p; simp [abs_lt]]
    exact isPreconnected_univ.prod isPreconnected_Ioo
  by_cases hneg : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ N p < 0
  · obtain ⟨p₀, hp₀, h0⟩ := hneg
    refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
    by_contra hle
    obtain ⟨p', hp', e⟩ := hpc.intermediate_value hp₀ hp hN.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, by push_cast at hle; show (0 : ℝ) ≤ N p; linarith⟩)
    exact hne p' hp' e
  · refine ⟨1, Or.inl rfl, fun p hp => ?_⟩
    rw [Int.cast_one, one_mul]
    exact (not_lt.1 fun h => hneg ⟨p, hp, h⟩).lt_of_ne' (hne p hp)

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
  (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
  (hwc : Continuous fun p => L (ι p) (w (ι p)))

include hι hemb hdι hrange hLc hLi hwc

/-- **Graph coordinates.**  A thin part of a band about a circle that is a graph in band
coordinates, read in the coordinates. -/
theorem exists_graph_coordinates (i : Fin g) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Circle → S} (hinj : Injective a)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ))
    (hv : ∀ s, HeegaardFloer.velocity a s ≠ 0) (hcirc : range (fun s => ι (a s)) = F.circle i)
    {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfp : Periodic f (2 * π)) (hfb : ∀ t, |f t| ≤ 1 / 4)
    (haΓ : ∀ t, a (Circle.exp t) = Γ (t, f t)) {ξ : ℤ}
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1))) :
    ∃ (ρ : ℤ) (ε₁ : ℝ) (T D : ℝ × ℝ → ℝ), (ρ = 1 ∨ ρ = -1) ∧ 0 < ε₁ ∧ ε₁ < B.ε i ∧
      ContinuousOn T (Icc (-ε₁) ε₁ ×ˢ univ) ∧ ContinuousOn D (Icc (-ε₁) ε₁ ×ˢ univ) ∧
      ∀ δ θ, |δ| ≤ ε₁ →
        T (δ, θ + 2 * π) = T (δ, θ) + ρ * (2 * π) ∧ D (δ, θ + 2 * π) = D (δ, θ) ∧
        ι (Γ (T (δ, θ), f (T (δ, θ)) + D (δ, θ))) = B.param i (δ, θ) ∧
        |D (δ, θ)| ≤ 1 / 4 ∧
        0 < (ρ : ℝ) * ξ * triple (L (B.param i (δ, θ)) (w (B.param i (δ, θ))))
          (F.levelVector i L (sideLoop (B.R i) δ θ) (sideVel (B.R i) θ))
          (bandVel ι L Γ (T (δ, θ), f (T (δ, θ)) + D (δ, θ)) (0, 1)) ∧
        (δ ≠ 0 → 0 < (ρ : ℝ) * ξ * B.o i * (δ * D (δ, θ))) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : T2Space S := hemb.t2Space
  have : Nonempty S := ⟨Γ 0⟩
  obtain ⟨Φ, ρ, hρ, hsurj, hper, hmono, hΦa, -⟩ :=
    B.exists_surface_angle hι hemb hdι hrange hLc hLi i hτ hsign hinj hc hv hcirc
  have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hΦΓ : ∀ θ, ι (Γ (Φ θ, f (Φ θ))) = B.param i (0, θ) := fun θ => by rw [← haΓ, hΦa]
  have hΦc : Continuous Φ := by
    have h : Continuous fun t => (ρ : ℝ) * Φ t := hmono.monotone.continuous_of_surjective
      fun y => by
      obtain ⟨t, ht⟩ := hsurj ((ρ : ℝ) * y)
      exact ⟨t, by simp only [ht, ← mul_assoc, hρ2, one_mul]⟩
    refine ((continuous_const (y := (ρ : ℝ))).mul h).congr fun t => ?_
    simp only [Pi.mul_apply, ← mul_assoc, hρ2, one_mul]
  have hper1 : ∀ θ, Φ (θ + 2 * π) = Φ θ + ρ * (2 * π) := fun θ => by simpa using hper θ 1
  have hfd : ∀ t, HasDerivAt f (deriv f t) t := fun t => (hf t).hasDerivAt
  set c : ℝ × ℝ → S := fun z => invFun ι (B.param i z) with hc'
  set P : ℝ × ℝ → ℝ × ℝ := fun z => windowLift Γ (Φ z.2) (c z) with hP
  set T : ℝ × ℝ → ℝ := fun z => (P z).1 with hT
  set D : ℝ × ℝ → ℝ := fun z => (P z).2 - f (P z).1 with hD
  set N : ℝ × ℝ → ℝ := fun z => triple (L (B.param i z) (w (B.param i z)))
    (F.levelVector i L (sideLoop (B.R i) z.1 z.2) (sideVel (B.R i) z.2))
    (bandVel ι L Γ (P z) (0, 1))
  have hε := B.ε_pos i
  have hιc : ∀ z : ℝ × ℝ, |z.1| ≤ B.ε i → ι (c z) = B.param i z := fun z hz =>
    invFun_eq (hrange.ge (F.exit_mem_level (B.crossing i z.1 z.2 hz)))
  -- the coordinates are periodic
  have hcp : ∀ δ θ (k : ℤ), c (δ, θ + k * (2 * π)) = c (δ, θ) := fun δ θ k => by
    simp only [hc', B.param_add_int]
  have hPp : ∀ δ θ (k : ℤ), P (δ, θ) ∈ window (Φ θ) → Γ (P (δ, θ)) = c (δ, θ) →
      P (δ, θ + k * (2 * π)) = P (δ, θ) + ((ρ * k : ℤ) * (2 * π), 0) := fun δ θ k h1 h2 => by
    set q := P (δ, θ) + ((((ρ * k : ℤ) : ℝ) * (2 * π), 0) : ℝ × ℝ)
    have hq : q ∈ window (Φ (θ + k * (2 * π))) := by
      refine ⟨by simpa [q] using h1.1, ?_⟩
      rw [hper]
      convert h1.2 using 2
      simp only [q, Prod.fst_add]
      push_cast
      ring
    have e : Γ q = c (δ, θ + k * (2 * π)) := by
      rw [hcp, ← h2, show q = ((P (δ, θ)).1 + ((ρ * k : ℤ) : ℝ) * (2 * π), (P (δ, θ)).2) from
        Prod.ext rfl (by simp [q]), hΓ.periodic_int]
    show windowLift Γ (Φ (θ + k * (2 * π))) (c (δ, θ + k * (2 * π))) = q
    rw [← e]
    exact hΓ.windowLift_apply hq
  -- near a point of the circle
  have hbase : ∀ θ, P (0, θ) = (Φ θ, f (Φ θ)) := fun θ => by
    show windowLift Γ (Φ θ) (invFun ι (B.param i (0, θ))) = _
    rw [← hΦΓ, leftInverse_invFun hemb.injective _]
    exact hΓ.windowLift_apply ⟨(hfb _).trans_lt (by norm_num), by simp [Real.pi_pos]⟩
  have hopen : ∀ {z : ℝ × ℝ}, |z.1| < B.ε i → ∀ᶠ x in 𝓝 z, |x.1| < B.ε i := fun hz =>
    (continuous_fst.abs.tendsto _).eventually (gt_mem_nhds hz)
  have hcc : ∀ z : ℝ × ℝ, |z.1| < B.ε i → ContinuousAt c z := fun z hz => by
    rw [ContinuousAt, hemb.tendsto_nhds_iff, hιc z hz.le]
    refine Tendsto.congr' ?_ (((B.continuousOn_param i).continuousAt (mem_of_superset (hopen hz)
      fun x hx => ⟨abs_le.1 (le_of_lt hx), mem_univ _⟩)).tendsto)
    exact (hopen hz).mono fun x hx => (hιc x hx.le).symm
  have hPc : ∀ θ, ∀ᶠ z in 𝓝 ((0 : ℝ), θ), |z.1| < B.ε i ∧ P z ∈ window (Φ z.2) ∧ Γ (P z) = c z ∧
      ContinuousAt P z := by
    intro θ
    set q : ℝ × ℝ := (Φ θ, f (Φ θ))
    have hq2 : |q.2| < 1 := (hfb _).trans_lt (by norm_num)
    have hcq : c (0, θ) = Γ q := by
      show invFun ι (B.param i (0, θ)) = _
      rw [← hΦΓ, leftInverse_invFun hemb.injective _]
    have hloc := hΓ.isLocalDiffeomorphAt q hq2
    set inv := hloc.localInverse
    have hsrc : c (0, θ) ∈ inv.source := hcq ▸ hloc.localInverse_mem_source
    have hinvq : inv (c (0, θ)) = q := by
      rw [hcq]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    have h0 : |((0 : ℝ), θ).1| < B.ε i := by simpa using hε
    have hic : ∀ z : ℝ × ℝ, |z.1| < B.ε i → c z ∈ inv.source →
        ContinuousAt (fun x => inv (c x)) z := fun z hz hs =>
      (hloc.localInverse_contMDiffOn.continuousOn.continuousAt
        (hloc.localInverse_open_source.mem_nhds hs)).comp (hcc z hz)
    have hsrc' : ∀ᶠ z in 𝓝 ((0 : ℝ), θ), c z ∈ inv.source :=
      (hcc _ h0).preimage_mem_nhds (hloc.localInverse_open_source.mem_nhds hsrc)
    have hwin : ∀ᶠ z in 𝓝 ((0 : ℝ), θ), inv (c z) ∈ window (Φ z.2) := by
      have h1 : ContinuousAt (fun z => |(inv (c z)).2|) ((0 : ℝ), θ) :=
        continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp (hic _ h0 hsrc))
      have h2 : ContinuousAt (fun z : ℝ × ℝ => |(inv (c z)).1 - Φ z.2|) ((0 : ℝ), θ) :=
        continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp (hic _ h0 hsrc)).sub
          (hΦc.comp continuous_snd).continuousAt)
      exact (h1.eventually_lt continuousAt_const (by rw [hinvq]; exact hq2)).and
        (h2.eventually_lt continuousAt_const (by
          rw [hinvq]
          simpa [q] using Real.pi_pos))
    have hlift : ∀ᶠ z in 𝓝 ((0 : ℝ), θ), |z.1| < B.ε i ∧ c z ∈ inv.source ∧
        inv (c z) ∈ window (Φ z.2) ∧ P z = inv (c z) := by
      filter_upwards [hopen h0, hsrc', hwin] with z h1 h2 h3
      refine ⟨h1, h2, h3, ?_⟩
      show windowLift Γ (Φ z.2) (c z) = _
      conv_lhs => rw [← hloc.localInverse_right_inv h2]
      exact hΓ.windowLift_apply h3
    filter_upwards [hlift, hlift.eventually_nhds] with z hz h5
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨h1, h4 ▸ h3, by rw [h4]; exact hloc.localInverse_right_inv h2,
      (hic z h1 h2).congr (h5.mono fun x hx => hx.2.2.2.symm)⟩
  -- the derivative at the circle
  have hderiv : ∀ θ, ∃ (r d : ℝ), 0 < (ρ : ℝ) * r ∧ 0 < (ρ : ℝ) * ξ * B.o i * d ∧
      HasDerivAt (fun t => D (t, θ)) d 0 ∧
      F.levelVector i L (sideLoop (B.R i) 0 θ) (sideVel (B.R i) θ) =
        bandVel ι L Γ (Φ θ, f (Φ θ)) (r, deriv f (Φ θ) * r) := by
    intro θ
    set q : ℝ × ℝ := (Φ θ, f (Φ θ))
    obtain ⟨G, A, hG0, hA, hGT, hX, hlv⟩ :=
      B.exists_band_reading hι hemb hdι hrange hLc hLi i hτ hsign θ (p := Γ q) (hΦΓ θ)
    set φ := chartAt ℂ (Γ q)
    have hqs : Γ q ∈ φ.source := mem_chart_source ℂ _
    set z₁ : ℂ → ℝ × ℝ := fun z => (z.re, θ + z.im) with hz₁
    have hz₁0 : z₁ 0 = (0, θ) := by simp [hz₁]
    have hz₁c : Continuous z₁ := Complex.continuous_re.prodMk
      (continuous_const.add Complex.continuous_im)
    -- the lift near the point
    have hPd : ∀ᶠ z in 𝓝 (0 : ℂ), Γ (P (z₁ z)) = φ.symm (G z) ∧ G z ∈ φ.target := by
      have h := (hz₁c.tendsto 0).eventually (hz₁0.symm ▸ hPc θ)
      filter_upwards [h, hGT] with z hz hz'
      obtain ⟨h1, -, h3, -⟩ := hz
      obtain ⟨h4, h5⟩ := hz'
      refine ⟨hemb.injective ?_, h4⟩
      rw [h3, hιc _ h1.le, h5]
    set Q : ℂ → ℝ × ℝ := fun z => P (z₁ z) with hQ
    have hQ0 : Q 0 = q := by rw [hQ]; simp only [hz₁0, hbase]; rfl
    have hloc := hΓ.isLocalDiffeomorphAt q ((hfb _).trans_lt (by norm_num))
    have hQc : ContinuousAt Q 0 :=
      (hz₁0.symm ▸ (hPc θ).self_of_nhds.2.2.2 : ContinuousAt P (z₁ 0)).comp hz₁c.continuousAt
    have hQe : Q =ᶠ[𝓝 (0 : ℂ)] fun z => hloc.localInverse (φ.symm (G z)) := by
      filter_upwards [hPd, hQc.preimage_mem_nhds
        (hloc.localInverse.open_target.mem_nhds (hQ0.symm ▸ hloc.localInverse_mem_target))]
        with z hz hz'
      rw [← hz.1]
      exact (hloc.localInverse_left_inv hz').symm
    obtain ⟨D', hD'⟩ : ∃ D' : ℂ →L[ℝ] ℝ × ℝ, HasFDerivAt Q D' 0 := by
      refine ⟨_, (mdifferentiableAt_iff_differentiableAt.1 ?_).hasFDerivAt⟩
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hQe
      have hsym : φ.symm (G 0) = Γ q := by rw [hG0]; exact φ.left_inv hqs
      refine ((hloc.localInverse_contMDiffOn.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds ?_)).mdifferentiableAt (by simp)).comp (0 : ℂ)
          (((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) (Γ q)).mdifferentiableAt_symm
            (hG0 ▸ mem_chart_target ℂ (Γ q))).comp (0 : ℂ)
            hA.hasMFDerivAt.mdifferentiableAt)
      show φ.symm (G 0) ∈ _
      rw [hsym]
      exact hloc.localInverse_mem_source
    have hAD : A = (bandDeriv Γ q).comp D' := by
      have hb : HasFDerivAt (fun x => φ (Γ x)) (bandDeriv Γ q) q := by
        have h := (hΓ.contMDiff.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt.2
        simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h
        exact hasFDerivWithinAt_univ.1 h
      have hb' : HasFDerivAt (fun x => φ (Γ x)) (bandDeriv Γ q) (Q 0) := by rw [hQ0]; exact hb
      refine hA.unique ((hb'.comp (0 : ℂ) hD').congr_of_eventuallyEq (hPd.mono fun z hz => ?_))
      show G z = φ (Γ (Q z))
      rw [show Γ (Q z) = φ.symm (G z) from hz.1, φ.right_inv hz.2]
    set r := (D' Complex.I).1 with hr
    set d := (D' 1).2 - deriv f (Φ θ) * (D' 1).1 with hd
    -- along the circle
    have hline : HasDerivAt (fun t : ℝ => Q (t * Complex.I)) (D' Complex.I) 0 :=
      hD'.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I) (by simp)
    have hcircle : (fun t : ℝ => Q (t * Complex.I)) = fun t => (Φ (θ + t), f (Φ (θ + t))) :=
      funext fun t => by simp [hQ, hz₁, hbase]
    rw [hcircle] at hline
    have hΦd : HasDerivAt (fun t => Φ (θ + t)) r 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hI2 : (D' Complex.I).2 = deriv f (Φ θ) * r :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).unique
        ((hfd (Φ θ)).comp_of_eq (0 : ℝ) hΦd (by simp))
    have hr0 : 0 ≤ (ρ : ℝ) * r := by
      have h := hΦd.const_mul (ρ : ℝ)
      rw [← h.deriv]
      exact Monotone.deriv_nonneg fun s t hst => hmono.monotone (by linarith : θ + s ≤ θ + t)
    -- the sign across
    have hid : (conj (A 1) * A Complex.I).im *
        surfaceTriple ι L w φ (φ (Γ q)) = -(r * d) * triple (L (ι (Γ q)) (w (ι (Γ q))))
          (bandVel ι L Γ q (1, 0)) (bandVel ι L Γ q (0, 1)) := by
      rw [hAD]
      simp only [ContinuousLinearMap.coe_comp, comp_apply]
      rw [← triple_bandVel hι, ← bandVelMap_apply, ← bandVelMap_apply, triple_linearMap,
        bandVelMap_apply, bandVelMap_apply, hI2, hd]
      ring
    have hS := hsign (Γ q) (φ (Γ q)) (mem_chart_target ℂ _)
    have hξq := hξ q ((hfb _).trans_lt (by norm_num))
    have hprod : 0 < r * d * (ξ : ℝ) * B.o i := by
      set X := (conj (A 1) * A Complex.I).im
      set St := surfaceTriple ι L w φ (φ (Γ q))
      set E := triple (L (ι (Γ q)) (w (ι (Γ q)))) (bandVel ι L Γ q (1, 0))
        (bandVel ι L Γ q (0, 1))
      have hτ2 : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
      have hξ2 : (ξ : ℝ) * ξ * E ^ 2 > 0 := by
        have := mul_pos hξq hξq
        linarith
      have h1 : X * ((τ : ℝ) * B.o i) * ((τ : ℝ) * St) * ((ξ : ℝ) * E) =
          -(r * d * ξ * B.o i) * E ^ 2 := by
        linear_combination (B.o i : ℝ) * ξ * E * hid + X * St * (B.o i) * ξ * E * hτ2
      have h2 : X * ((τ : ℝ) * B.o i) * ((τ : ℝ) * St) * ((ξ : ℝ) * E) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hX hS) hξq
      rw [h1, neg_mul, neg_lt_zero] at h2
      exact pos_of_mul_pos_left h2 (sq_nonneg E)
    have hr1 : 0 < (ρ : ℝ) * r := by
      refine lt_of_le_of_ne hr0 fun e => hprod.ne' ?_
      rw [show r = (ρ : ℝ) * ((ρ : ℝ) * r) by rw [← mul_assoc, hρ2, one_mul], ← e]
      ring
    refine ⟨r, d, hr1, ?_, ?_, ?_⟩
    · have e : (ρ : ℝ) * r * ((ρ : ℝ) * ξ * B.o i * d) = r * d * ξ * B.o i := by
        linear_combination r * d * (ξ : ℝ) * B.o i * hρ2
      exact pos_of_mul_pos_right (e ▸ hprod) hr1.le
    · have hre : HasDerivAt (fun t : ℝ => Q (t : ℂ)) (D' 1) 0 :=
        hD'.comp_hasDerivAt_of_eq (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)
      have hre' : HasDerivAt (fun t : ℝ => P (t, θ)) (D' 1) 0 := by
        refine hre.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp [hQ, hz₁]
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hre').sub
        ((hfd (Φ θ)).comp_of_eq (0 : ℝ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hre') ?_)
      simp [hbase]
    · rw [← hlv, chartVel_self ι L hι, hAD]
      show bandVel ι L Γ q (D' Complex.I) = _
      exact congrArg _ (Prod.ext rfl hI2)
  -- good parameters
  have hwl : ∀ z : ℝ × ℝ, |z.1| < B.ε i → ContinuousAt
      (fun z => F.levelVector i L (sideLoop (B.R i) z.1 z.2) (sideVel (B.R i) z.2)) z :=
        fun z hz => by
    refine ContinuousOn.continuousAt (s := B.strip i) ?_ (mem_of_superset (hopen hz) fun x hx =>
      ⟨abs_le.1 (le_of_lt hx), mem_univ _⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous_levelVector i L hLc
      ((continuous_sideLoop (B.R i)).comp continuous_subtype_val)
      ((continuous_sideVel (B.R i)).comp (continuous_snd.comp continuous_subtype_val))
      fun p => B.sideLoop_mem i p.2
  have hgood : ∀ θ, ∀ᶠ z in 𝓝 ((0 : ℝ), θ), |z.1| < B.ε i ∧ P z ∈ window (Φ z.2) ∧
      Γ (P z) = c z ∧ ContinuousAt P z ∧ |D z| ≤ 1 / 4 ∧ 0 < (ρ : ℝ) * ξ * N z := by
    intro θ
    have hP0 := (hPc θ).self_of_nhds.2.2.2
    have hD0 : D (0, θ) = 0 := by simp [hD, hbase]
    have hDc : ContinuousAt D (0, θ) :=
      (continuous_snd.continuousAt.comp hP0).sub
        (hf.continuous.continuousAt.comp (continuous_fst.continuousAt.comp hP0))
    have hNc : ContinuousAt N (0, θ) := by
      have ht : Continuous fun q : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) => triple q.1 q.2.1 q.2.2 := by
        unfold triple
        fun_prop
      refine ht.continuousAt.comp (ContinuousAt.prodMk ?_ ((hwl _ (by simpa using hε)).prodMk ?_))
      · refine (hwc.continuousAt.comp (hcc (0, θ) (by simpa using hε))).congr ?_
        filter_upwards [hopen (z := ((0 : ℝ), θ)) (by simpa using hε)] with z hz
        exact congrArg (fun x => L x (w x)) (hιc z hz.le)
      · exact (continuous_bandVel hι hLc hΓ).continuousAt.comp (hP0.prodMk continuousAt_const)
    obtain ⟨r, d, hr, -, -, hlv⟩ := hderiv θ
    have hN0 : 0 < (ρ : ℝ) * ξ * N (0, θ) := by
      have e : N (0, θ) = r * triple (L (ι (Γ (Φ θ, f (Φ θ)))) (w (ι (Γ (Φ θ, f (Φ θ))))))
          (bandVel ι L Γ (Φ θ, f (Φ θ)) (1, 0)) (bandVel ι L Γ (Φ θ, f (Φ θ)) (0, 1)) := by
        show triple _ _ _ = _
        rw [hlv, hbase, ← congrArg (fun x => L x (w x)) (hΦΓ θ), ← bandVelMap_apply,
          ← bandVelMap_apply, triple_linearMap]
        simp [bandVelMap_apply]
      rw [e]
      have := mul_pos hr (hξ (Φ θ, f (Φ θ)) ((hfb _).trans_lt (by norm_num)))
      linarith
    filter_upwards [hPc θ, hDc.abs.eventually_lt continuousAt_const
      (show |D (0, θ)| < 1 / 4 by rw [hD0]; norm_num),
      (continuousAt_const.mul hNc).eventually (lt_mem_nhds hN0)] with z hz h1 h2
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, h1.le, h2⟩
  -- one height for all angles
  have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π), |δ| < B.ε i ∧
      P (δ, θ) ∈ window (Φ θ) ∧ Γ (P (δ, θ)) = c (δ, θ) ∧ ContinuousAt P (δ, θ) ∧
      |D (δ, θ)| ≤ 1 / 4 ∧ 0 < (ρ : ℝ) * ξ * N (δ, θ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => hgood θ
  obtain ⟨e₀, he₀, hev⟩ := Metric.eventually_nhds_iff.1 hall
  set ε₁ := min (e₀ / 2) (B.ε i / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by linarith)
  have hgen : ∀ δ θ, |δ| ≤ ε₁ → |δ| < B.ε i ∧ P (δ, θ) ∈ window (Φ θ) ∧
      Γ (P (δ, θ)) = c (δ, θ) ∧ ContinuousAt P (δ, θ) ∧
      |D (δ, θ)| ≤ 1 / 4 ∧ 0 < (ρ : ℝ) * ξ * N (δ, θ) := by
    intro δ θ hδ
    set θ₀ := toIcoMod Real.two_pi_pos 0 θ
    set k := toIcoDiv Real.two_pi_pos 0 θ
    have hθ₀ : θ₀ ∈ Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    have hθ : θ = θ₀ + k * (2 * π) := by
      conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ]
      rw [zsmul_eq_mul]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hev (y := δ) (by
      rw [Real.dist_eq, sub_zero]
      exact hδ.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
      θ₀ ⟨hθ₀.1, by linarith [hθ₀.2]⟩
    have hPe := hPp δ θ₀ k h2 h3
    rw [← hθ] at hPe
    have hwin : P (δ, θ) ∈ window (Φ θ) := by
      rw [hPe]
      refine ⟨by simpa using h2.1, ?_⟩
      rw [hθ, hper]
      convert h2.2 using 2
      simp only [Prod.fst_add]
      push_cast
      ring
    have hΓP : Γ (P (δ, θ)) = c (δ, θ) := by
      rw [hPe, show P (δ, θ₀) + ((((ρ * k : ℤ) : ℝ) * (2 * π), 0) : ℝ × ℝ) =
        ((P (δ, θ₀)).1 + ((ρ * k : ℤ) : ℝ) * (2 * π), (P (δ, θ₀)).2) from
        Prod.ext rfl (by simp), hΓ.periodic_int, h3, hθ, hcp]
    have hPcont : ContinuousAt P (δ, θ) := by
      set sh : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 - k * (2 * π)) with hsh
      have hsh0 : sh (δ, θ) = (δ, θ₀) := by simp [hsh, hθ]
      have hsc : Continuous sh := by fun_prop
      have hnear : ∀ᶠ z in 𝓝 (δ, θ₀), P z ∈ window (Φ z.2) ∧ Γ (P z) = c z := by
        set q := P (δ, θ₀)
        have hloc := hΓ.isLocalDiffeomorphAt q h2.1
        have hsrc : c (δ, θ₀) ∈ hloc.localInverse.source := h3 ▸ hloc.localInverse_mem_source
        have hic : ContinuousAt (fun x => hloc.localInverse (c x)) (δ, θ₀) :=
          (hloc.localInverse_contMDiffOn.continuousOn.continuousAt
            (hloc.localInverse_open_source.mem_nhds hsrc)).comp (hcc _ h1)
        have hq0 : hloc.localInverse (c (δ, θ₀)) = q := by
          rw [← h3]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
        filter_upwards [(hcc _ h1).preimage_mem_nhds (hloc.localInverse_open_source.mem_nhds hsrc),
          (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hic)).eventually_lt
            continuousAt_const (show |(hloc.localInverse (c (δ, θ₀))).2| <
              1 by rw [hq0]; exact h2.1),
          (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hic).sub
            (hΦc.comp continuous_snd).continuousAt)).eventually_lt continuousAt_const
            (show |(hloc.localInverse (c (δ, θ₀))).1 - Φ θ₀| < π by rw [hq0]; exact h2.2)]
          with z hz1 hz2 hz3
        have hm : hloc.localInverse (c z) ∈ window (Φ z.2) := ⟨hz2, hz3⟩
        have e : P z = hloc.localInverse (c z) := by
          show windowLift Γ (Φ z.2) (c z) = _
          conv_lhs => rw [← hloc.localInverse_right_inv hz1]
          exact hΓ.windowLift_apply hm
        exact ⟨e ▸ hm, by rw [e]; exact hloc.localInverse_right_inv hz1⟩
      refine (((hsh0.symm ▸ h4 : ContinuousAt P (sh (δ, θ))).comp hsc.continuousAt).add
        (continuousAt_const (y := ((((ρ * k : ℤ) : ℝ) * (2 * π), 0) : ℝ × ℝ)))).congr ?_
      filter_upwards [hsc.continuousAt.eventually (hsh0.symm ▸ hnear)] with z hz
      show P (sh z) + _ = P z
      rw [← hPp (sh z).1 (sh z).2 k hz.1 hz.2]
      simp [hsh]
    refine ⟨h1, hwin, hΓP, hPcont, ?_, ?_⟩
    · convert h5 using 1
      simp only [hD, hPe, Prod.fst_add, Prod.snd_add, add_zero]
      rw [show f ((P (δ, θ₀)).1 + ((ρ * k : ℤ) : ℝ) * (2 * π)) = f (P (δ, θ₀)).1 from
        hfp.int_mul (ρ * k) _]
    · convert h6 using 2
      have e1 := B.periodic_levelVector_side i δ
      have e1' : F.levelVector i L (sideLoop (B.R i) δ (θ₀ + k * (2 * π)))
          (sideVel (B.R i) (θ₀ + k * (2 * π))) =
          F.levelVector i L (sideLoop (B.R i) δ θ₀) (sideVel (B.R i) θ₀) := e1.int_mul k θ₀
      show triple _ _ _ = triple _ _ _
      rw [hPe, hθ, B.param_add_int, e1']
      congr 1
      have e2 : Γ (P (δ, θ₀) + ((((ρ * k : ℤ) : ℝ) * (2 * π), 0) : ℝ × ℝ)) = Γ (P (δ, θ₀)) := by
        rw [show P (δ, θ₀) + ((((ρ * k : ℤ) : ℝ) * (2 * π), 0) : ℝ × ℝ) =
          ((P (δ, θ₀)).1 + ((ρ * k : ℤ) : ℝ) * (2 * π), (P (δ, θ₀)).2) from
          Prod.ext rfl (by simp), hΓ.periodic_int]
      show L _ _ = L _ _
      rw [hΓ.bandDeriv_eq_of_apply_eq (by simpa using h2.1) h2.1 e2]
      exact congrArg (fun x => L (ι x) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x
        (bandDeriv Γ (P (δ, θ₀)) (0, 1)))) e2
  have hmem : ∀ {δ}, δ ∈ Icc (-ε₁) ε₁ → |δ| ≤ ε₁ := fun h => abs_le.2 h
  have hPon : ContinuousOn P (Icc (-ε₁) ε₁ ×ˢ univ) := fun z hz =>
    (hgen z.1 z.2 (hmem hz.1)).2.2.2.1.continuousWithinAt
  have hTon : ContinuousOn T (Icc (-ε₁) ε₁ ×ˢ univ) := continuous_fst.comp_continuousOn hPon
  have hDon : ContinuousOn D (Icc (-ε₁) ε₁ ×ˢ univ) :=
    (continuous_snd.comp_continuousOn hPon).sub (hf.continuous.comp_continuousOn hTon)
  have heq : ∀ δ θ, |δ| ≤ ε₁ → ι (Γ (T (δ, θ), f (T (δ, θ)) + D (δ, θ))) = B.param i (δ, θ) :=
    fun δ θ hδ => by
      obtain ⟨h1, -, h3, -⟩ := hgen δ θ hδ
      rw [show ((T (δ, θ), f (T (δ, θ)) + D (δ, θ)) : ℝ × ℝ) = P (δ, θ) from
        Prod.ext rfl (by simp [hT, hD]), h3, hιc _ h1.le]
  -- the sign of the height
  have hDne : ∀ δ θ, |δ| ≤ ε₁ → δ ≠ 0 → D (δ, θ) ≠ 0 := fun δ θ hδ hne e => by
    have h := heq δ θ hδ
    rw [e, add_zero] at h
    obtain ⟨t, ht⟩ := hsurj (T (δ, θ))
    rw [← ht, hΦΓ] at h
    refine hne (B.eq_of_param i ⟨?_, mem_univ _⟩ ⟨?_, mem_univ _⟩ h).1.symm
    · exact ⟨by linarith, hε.le⟩
    · exact abs_le.1 (hgen δ θ hδ).1.le
  have hsigned : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ δ θ, 0 < σ * δ → |δ| ≤ ε₁ →
      0 < (ρ : ℝ) * ξ * B.o i * (δ * D (δ, θ)) := by
    intro σ hσ δ θ hσδ hδ
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set E : ℝ × ℝ → ℝ := fun z => (ρ : ℝ) * ξ * B.o i * (σ * D (σ * z.1, z.2))
    have habs : ∀ x : ℝ, 0 < x → x ≤ ε₁ → |σ * x| ≤ ε₁ := fun x hx hx' => by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hx, hx']
    have hE : ContinuousOn E (Ioc 0 ε₁ ×ˢ univ) := continuousOn_const.mul (continuousOn_const.mul
      (hDon.comp (f := fun z : ℝ × ℝ => (σ * z.1, z.2)) (by fun_prop) fun z hz =>
        ⟨abs_le.1 (habs z.1 hz.1.1 hz.1.2), mem_univ _⟩))
    have hE0 : ∀ z ∈ Ioc 0 ε₁ ×ˢ (univ : Set ℝ), E z ≠ 0 := by
      rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, -⟩
      have h1 : (ρ : ℝ) ≠ 0 := by rcases hρ with rfl | rfl <;> norm_num
      have h2 : (B.o i : ℝ) ≠ 0 := by rcases B.o_eq i with e | e <;> rw [e] <;> norm_num
      have h3 : (ξ : ℝ) ≠ 0 := fun e => by simpa [e] using hξ 0 (by simp)
      have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) h2)
        (mul_ne_zero hσ0 (hDne _ y (habs x hx hx') (mul_ne_zero hσ0 hx.ne')))
    -- positive at one point
    obtain ⟨-, d, -, hd, hDd, -⟩ := hderiv θ
    have hD00 : D (0, θ) = 0 := by simp [hD, hbase]
    obtain ⟨x₀, hx₀, hx₀p⟩ : ∃ x ∈ Ioc (0 : ℝ) ε₁, 0 < E (x, θ) := by
      have h2 : HasDerivAt (fun x => D (σ * x, θ)) (σ * d) 0 := by
        have := hDd.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul σ) (by simp)
        simpa [Function.comp_def, mul_comm] using this
      have h3 := (h2.const_mul ((ρ : ℝ) * ξ * B.o i * σ)).tendsto_slope
      have hpos : 0 < (ρ : ℝ) * ξ * B.o i * σ * (σ * d) := by
        rw [mul_assoc, ← mul_assoc σ σ, hσ2, one_mul]; exact hd
      obtain ⟨x, hx, hxI⟩ := (((h3.mono_left (nhdsWithin_mono (0 : ℝ) fun x
        (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)).eventually
        (lt_mem_nhds hpos)).and (Ioc_mem_nhdsGT hε₁0)).exists
      refine ⟨x, hxI, ?_⟩
      simp only [slope_def_field, mul_zero, hD00, sub_zero] at hx
      have := mul_pos hx hxI.1
      rw [div_mul_cancel₀ _ hxI.1.ne'] at this
      show 0 < (ρ : ℝ) * ξ * B.o i * (σ * D (σ * x, θ))
      linarith
    have hx : σ * δ ∈ Ioc (0 : ℝ) ε₁ := ⟨hσδ, by
      calc σ * δ ≤ |σ * δ| := le_abs_self _
        _ = |δ| := by rcases hσ with rfl | rfl <;> simp
        _ ≤ ε₁ := hδ⟩
    have hpos : 0 < E (σ * δ, θ) := by
      by_contra hle
      obtain ⟨z, hz, e⟩ := (isPreconnected_Ioc.prod isPreconnected_univ).intermediate_value
        (show ((σ * δ, θ) : ℝ × ℝ) ∈ Ioc 0 ε₁ ×ˢ univ from ⟨hx, mem_univ _⟩)
        (show ((x₀, θ) : ℝ × ℝ) ∈ Ioc 0 ε₁ ×ˢ univ from ⟨hx₀, mem_univ _⟩) hE
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hx₀p.le⟩)
      exact hE0 z hz e
    have := mul_pos hpos hσδ
    simp only [E, ← mul_assoc σ σ δ, hσ2, one_mul] at this
    have e : (ρ : ℝ) * ξ * B.o i * (σ * D (δ, θ)) * (σ * δ) =
        (ρ : ℝ) * ξ * B.o i * (δ * D (δ, θ)) := by
      linear_combination (ρ : ℝ) * ξ * B.o i * δ * D (δ, θ) * hσ2
    linarith
  refine ⟨ρ, ε₁, T, D, hρ, hε₁0, (min_le_right _ _).trans_lt (by linarith), hTon, hDon,
    fun δ θ hδ => ?_⟩
  obtain ⟨-, h2, h3, -, h5, h6⟩ := hgen δ θ hδ
  have hPe := hPp δ θ 1 h2 h3
  simp only [Int.cast_one, one_mul, mul_one] at hPe
  refine ⟨?_, ?_, heq δ θ hδ, h5, ?_, fun hne => ?_⟩
  · simp [hT, hPe]
  · simp only [hD, hPe, Prod.fst_add, Prod.snd_add, add_zero]
    rw [show f ((P (δ, θ)).1 + (ρ : ℝ) * (2 * π)) = f (P (δ, θ)).1 from hfp.int_mul ρ _]
  · rw [show ((T (δ, θ), f (T (δ, θ)) + D (δ, θ)) : ℝ × ℝ) = P (δ, θ) from
      Prod.ext rfl (by simp [hT, hD])]
    exact h6
  · rcases lt_or_gt_of_ne hne with h | h
    · exact hsigned (-1) (Or.inr rfl) δ θ (by linarith) hδ
    · exact hsigned 1 (Or.inl rfl) δ θ (by linarith) hδ

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
