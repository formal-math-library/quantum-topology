/-
The turns at the ends of a one-manifold of discs, along a segment that moves with the disc.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Turns

/-!
# Hits on a moving segment

Let conditions cut out a one-manifold of discs, and let a function `T`, the time, change along it.
A function `E` makes a path along the segment of the strip at the height `τ - T w`, for each disc
`w`.  This path passes the origin where the disc meets the zeros of `E`, and now the sign of such a
zero is that of the change of its height above the segment.

## Main definitions

* `SeidelSmith.HasMovingHitSign o J φ G T E a u ε`, `SeidelSmith.movingHitSign`: the sign of a zero.

## Main results

* `SeidelSmith.IsCutOut.exists_isPassage_moving`: passages of the paths.
* `SeidelSmith.IsCutOut.exists_isPassage_movingHits`: the hits of a disc are finitely many passages.
* `SeidelSmith.IsCutOut.sum_sign_mul_turnsBetween_moving`: **the turns at the ends**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis SymplecticKhovanov ContinuousLog
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

section Sign

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The disc `u` of a set that the conditions `G` cut out meets the zeros of `E` at the point `a`,
and `ε` is the sign of the derivatives of the conditions and of the height of the zero above a
segment that goes down by the time `T`. -/
def HasMovingHitSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (T : C(closedBall (0 : ℂ) 1, X) → ℝ) (E : X → ℂ)
    (a : ℂ) (u : C(closedBall (0 : ℂ) 1, X)) (ε : ℤ) : Prop :=
  ∃ (h : MeanCondition d X k) (g : MeanCondition d X 1),
    h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
    g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (fun w _ => T w) u ∧
    HasFieldSign o J φ u (fun v => Fin.append (h.slope (stripForm u) v) fun i =>
      hitHeight E (stripForm u) a v + g.slope (stripForm u) v i) ε

open Classical in
/-- The sign with which the disc `u` meets the zeros of `E` at `a`, for a segment that goes down by
the time `T`; zero if there is none. -/
def movingHitSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (T : C(closedBall (0 : ℂ) 1, X) → ℝ) (E : X → ℂ)
    (a : ℂ) (u : C(closedBall (0 : ℂ) 1, X)) : ℤ :=
  if HasMovingHitSign o J φ G T E a u 1 then 1
  else if HasMovingHitSign o J φ G T E a u (-1) then -1 else 0

end Sign

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {T : C(closedBall (0 : ℂ) 1, X) → ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- A function that is a mean near each disc is continuous on a set of discs. -/
theorem IsCutOut.continuous_of_isGermAt (hG : IsCutOut J φ G S) (hTg : ∀ w ∈ S,
    ∃ g : MeanCondition d X 1, g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
      (fun w _ => T w) w) : Continuous fun w : S => T w.1 := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨g, hg, hgT⟩ := hTg w.1 w.2
  have h1 : (fun u : S => T u.1) =ᶠ[𝓝 w] fun u => g.value (stripForm u.1) 0 :=
    ((hG.tendsto_val w).eventually hgT).mono fun u hu => congrFun hu 0
  exact (((continuous_apply 0).continuousAt.comp ((MeanCondition.continuousAt_value hg).comp
    continuous_subtype_val.continuousAt))).congr h1.symm

/-- The values of a function along discs are continuous in the disc and the point of a segment that
moves with it. -/
theorem continuousOn_planeForm_moving {X : Type*} [TopologicalSpace X] {E : X → ℂ}
    (hE : Continuous E) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    {S : Set C(closedBall (0 : ℂ) 1, X)} {h : S → ℝ} (hh : Continuous h) :
    ContinuousOn (fun x : S × ℝ => planeForm E (stripForm x.1.1) (segmentPoint s₀ s₁ (h x.1) x.2))
      (univ ×ˢ Icc 0 1) := by
  obtain ⟨f, hf, hfu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  refine ContinuousOn.congr (f := fun x : S × ℝ => E (f (x.1.1, s₀ + x.2 * (s₁ - s₀), h x.1)))
    (hE.comp (hf.comp (by fun_prop))).continuousOn fun x hx => ?_
  exact congrArg E (hfu _ _ (TR.openStrip_subset_strip
    (segmentPoint_mem_openStrip _ hs₀ hs hs₁ hx.2))).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- **The time along a curve of discs** changes by the derivative of the mean that it is. -/
theorem hasDerivAt_of_isGermAt (hp : 2 < p) (hp' : p ≠ ⊤) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {w : C(closedBall (0 : ℂ) 1, X)}
    {γ : ℝ → StripSections d p} {η : StripSections d p} {κ : ℝ → C(closedBall (0 : ℂ) 1, X)} {s : ℝ}
    (hγ : HasDerivAt γ η s) (hw : IsSectionOf Φ ρ (γ s) w)
    (hsec : ∀ᶠ t in 𝓝 s, IsSectionOf Φ ρ (γ t) (κ t)) {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hκ : Tendsto κ (𝓝 s) (𝓝[M] w)) {g : MeanCondition d X 1}
    (hg : g.IsGermAt M (fun w _ => T w) w) :
    HasDerivAt (fun t => T (κ t)) (g.slope (stripForm w) (fun q =>
      GLUB.fibreDeriv Φ (q, CR.rep (γ s) q) (CR.rep η q)) 0) s := by
  obtain ⟨L, hL, hL'⟩ := g.hasStrictFDerivAt_value hp hp' hc hw hg.1
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
    0).hasFDerivAt.comp _ hL.hasFDerivAt).comp_hasDerivAt s hγ
  refine (h1.congr_deriv (congrFun (hL' η) 0)).congr_of_eventuallyEq ?_
  filter_upwards [hsec, hκ.eventually hg.2] with t ht ht'
  exact (congrFun ht' 0).trans (congrFun (g.value_congr fun q hq =>
    ht.2 q (g.support_subset_strip hq)) 0)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- The values of a function on a moving segment along a curve of discs that are sections of a chart
family. -/
theorem hasFDerivAt_planeForm_moving (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {w : C(closedBall (0 : ℂ) 1, X)}
    {γ : ℝ → StripSections d p} {η : StripSections d p} {κ : ℝ → C(closedBall (0 : ℂ) 1, X)}
    (hγ : HasDerivAt γ η 0) (hw : IsSectionOf Φ ρ (γ 0) w)
    (hws : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm w) openStrip)
    (hsec : ∀ᶠ s in 𝓝 0, IsSectionOf Φ ρ (γ s) (κ s)) {E : X → ℂ}
    (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (hs₁ : s₁ < 1) {h : ℝ → ℝ} {b h' t : ℝ} (hh : HasDerivAt h h' 0) (hb : h 0 = b)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hd : deriv (planeForm E (stripForm w)) (segmentPoint s₀ s₁ b t) ≠ 0) :
    HasFDerivAt (fun z : ℂ => planeForm E (stripForm (κ z.re)) (segmentPoint s₀ s₁ (h z.re) z.im))
      (Complex.reCLM.smulRight (derivAt (E := Fin d → ℂ) E
          (stripForm w (Complex.equivRealProdCLM (segmentPoint s₀ s₁ b t)))
          (GLUB.fibreDeriv Φ (Complex.equivRealProdCLM (segmentPoint s₀ s₁ b t),
            CR.rep (γ 0) (Complex.equivRealProdCLM (segmentPoint s₀ s₁ b t)))
            (CR.rep η (Complex.equivRealProdCLM (segmentPoint s₀ s₁ b t)))) +
          h' * (Complex.I * deriv (planeForm E (stripForm w)) (segmentPoint s₀ s₁ b t))) +
        Complex.imCLM.smulRight (((s₁ - s₀ : ℝ) : ℂ) *
          deriv (planeForm E (stripForm w)) (segmentPoint s₀ s₁ b t))) (t * Complex.I) := by
  subst hb
  set q : ℝ × ℝ := Complex.equivRealProdCLM (segmentPoint s₀ s₁ (h 0) t) with hq
  have hqo : q ∈ openStrip := segmentPoint_mem_openStrip _ hs₀ hs hs₁ (Ioo_subset_Icc_self ht)
  have hq' : q = (s₀ + t * (s₁ - s₀), h 0) := rfl
  have h1 : ∀ x y : ℝ, fderiv ℝ (E ∘ stripForm w) q (x, y) = (x + y * Complex.I) *
      deriv (planeForm E (stripForm w)) (segmentPoint s₀ s₁ (h 0) t) := fun x y => by
    have h2 : HasFDerivAt (planeForm E (stripForm w) ∘ Complex.equivRealProdCLM.symm) _ q :=
      ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt
    have h3 : planeForm E (stripForm w) ∘ Complex.equivRealProdCLM.symm = E ∘ stripForm w :=
      funext fun x => by simp [planeForm]
    rw [h3] at h2
    rw [h2.fderiv]
    simp [Complex.equivRealProdCLM_symm_apply]
  have h2 := hasFDerivAt_comp_section hp hp' hc hγ hw hqo
    (((TR.contDiffOn_rep hc hw hws).contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt
      (by simp)) (hE _)
  have hB : HasFDerivAt (fun z : ℂ => (z.re, s₀ + z.im * (s₁ - s₀), h z.re))
      (Complex.reCLM.prod ((Complex.imCLM.smulRight (s₁ - s₀)).prod
        (Complex.reCLM.smulRight h'))) (t * Complex.I) := by
    have h4 := HasDerivAt.comp_hasFDerivAt_of_eq (t * Complex.I : ℂ) hh Complex.reCLM.hasFDerivAt
      (by simp)
    exact Complex.reCLM.hasFDerivAt.prodMk ((((Complex.imCLM.smulRight
      (s₁ - s₀)).hasFDerivAt).const_add s₀).prodMk (h4.congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [mul_comm])))
  have hB0 : ((t * Complex.I : ℂ).re, s₀ + (t * Complex.I : ℂ).im * (s₁ - s₀),
      h (t * Complex.I : ℂ).re) = (0, q) := by
    simp [hq']
  refine ((HasFDerivAt.comp (t * Complex.I : ℂ) (hB0 ▸ h2) hB).congr_fderiv
    ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply, h1,
      Complex.real_smul]
    push_cast
    ring
  · have h3 : Tendsto Complex.re (𝓝 (t * Complex.I)) (𝓝 0) :=
      Complex.continuous_re.tendsto' _ _ (by simp)
    have h4 : Tendsto Complex.im (𝓝 (t * Complex.I)) (𝓝 t) :=
      Complex.continuous_im.tendsto' _ _ (by simp)
    filter_upwards [h3.eventually hsec, h4.eventually (isOpen_Ioo.mem_nhds ht)] with z h5 h6
    exact congrArg E (h5.2 _ (TR.openStrip_subset_strip
      (segmentPoint_mem_openStrip _ hs₀ hs hs₁ (Ioo_subset_Icc_self h6))))

/-- **Passages.**  Let a disc of a set cut out by conditions meet the zeros of `E` on the moving
segment finitely often, each time with a sign.  Then the path of `E` along the segment passes the
origin, in the direction of the coordinates of the set, with these signs. -/
theorem IsCutOut.exists_isPassage_moving (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hTg : ∀ w ∈ S, ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun w _ => T w) w) (w : S)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1) {Z : Finset ℝ}
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1,
      planeForm E (stripForm w.1) (segmentPoint s₀ s₁ (τ - T w.1) t) = 0 → t ∈ Z)
    (hZ' : ∀ t ∈ Z, t ∈ Ioo (0 : ℝ) 1 ∧
      planeForm E (stripForm w.1) (segmentPoint s₀ s₁ (τ - T w.1) t) = 0 ∧
      deriv (planeForm E (stripForm w.1)) (segmentPoint s₀ s₁ (τ - T w.1) t) ≠ 0 ∧
      ∃ ε ≠ 0, HasMovingHitSign o J φ G T E (segmentPoint s₀ s₁ (τ - T w.1) t) w.1 ε) :
    ∃ (κ : ℝ → S) (L : ℝ → ℂ →L[ℝ] ℂ), IsPassage (positiveCoordinates o J φ G S)
        (fun u t => planeForm E (stripForm u.1) (segmentPoint s₀ s₁ (τ - T u.1) t)) w κ Z L ∧
      ∀ t ∈ Z, orientationSign (L t) =
        movingHitSign o J φ G T E (segmentPoint s₀ s₁ (τ - T w.1) t) w.1 := by
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨κ, γ, η, hκ0, hκc, hκd, hγ0, hγ, hsec, hsign⟩ := hG.exists_curve (o := o) hp hp' hα hβ hT
    hJ hF h𝒥 hreg w hc hξ
  subst hγ0
  obtain ⟨g₀, hg₀⟩ := hTg w.1 w.2
  have hκw : Tendsto (fun s => (κ s).1) (𝓝 0)
      (𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] w.1) :=
    (hG.tendsto_val w).comp (hκ0 ▸ hκc.self_of_nhds.tendsto)
  have hder := fun {g : MeanCondition d X 1} hg =>
    hasDerivAt_of_isGermAt (T := T) (g := g) hp hp' hc hγ hξ hsec hκw hg
  set T' : ℝ := g₀.slope (stripForm w.1) (fun q =>
    GLUB.fibreDeriv Φ (q, CR.rep (γ 0) q) (CR.rep η q)) 0 with hT'
  have hder₀ : HasDerivAt (fun s => T (κ s).1) T' 0 := hder hg₀
  set q : ℝ → ℝ × ℝ := fun t => (s₀ + t * (s₁ - s₀), τ - T w.1) with hq
  have hqo : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ openStrip := fun t ht =>
    segmentPoint_mem_openStrip _ hs₀ hs hs₁ ht
  -- the change of the height along the curve
  let ζ : ℝ → Fin d → ℂ := fun t =>
    GLUB.fibreDeriv Φ (q t, CR.rep (γ 0) (q t)) (CR.rep η (q t))
  let D : ℝ → ℂ := fun t => derivAt (E := Fin d → ℂ) E (stripForm w.1 (q t)) (ζ t)
  let c : ℝ → ℂ := fun t => deriv (planeForm E (stripForm w.1))
    (segmentPoint s₀ s₁ (τ - T w.1) t)
  have hheight : ∀ t, ∀ ε ≠ 0,
      HasMovingHitSign o J φ G T E (segmentPoint s₀ s₁ (τ - T w.1) t) w.1 ε →
      (SignType.sign (-(D t / c t).im + T') : ℤ) = ε := fun t ε hε ⟨h, g, hh, hg, hfs⟩ => by
    obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg.1
    let A : (Fin d → ℂ) →L[ℝ] ℂ := derivAt (E := Fin d → ℂ) E (stripForm w.1 (q t))
    let l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ := (LinearMap.pi fun _ =>
      -(Complex.imLm ∘ₗ LinearMap.mulRight ℝ (c t)⁻¹ ∘ₗ
        (A.comp (GLUB.fibreDeriv Φ (q t, CR.rep (γ 0) (q t)))).toLinearMap ∘ₗ
          LinearMap.proj (φ := fun _ => Fin d → ℂ) (q t) ∘ₗ CR.rep)) + Lg.toLinearMap
    have hl : ∀ v, l v = fun i => hitHeight E (stripForm w.1)
        (segmentPoint s₀ s₁ (τ - T w.1) t) (fun q =>
          GLUB.fibreDeriv Φ (q, CR.rep (γ 0) q) (CR.rep v q)) + g.slope (stripForm w.1) (fun q =>
            GLUB.fibreDeriv Φ (q, CR.rep (γ 0) q) (CR.rep v q)) i := fun v => funext fun i => by
      rw [hitHeight, div_eq_mul_inv, ← hLg]
      rfl
    have h1 := hsign h _ l ε hh hε hl hfs
    rw [hl] at h1
    rwa [hT', (hder hg₀).unique (hder hg)]
  have hdet : ∀ t, ∀ L : ℂ →L[ℝ] ℂ, L 1 = D t + ((-T' : ℝ) : ℂ) * (Complex.I * c t) →
      L Complex.I = ((s₁ - s₀ : ℝ) : ℂ) * c t → c t ≠ 0 →
      planeDet L = (s₁ - s₀) * Complex.normSq (c t) * (-(D t / c t).im + T') :=
    fun t L h1 h2 h0 => by
    have h3 : D t = D t / c t * c t := (div_mul_cancel₀ _ h0).symm
    rw [planeDet, h1, h2]
    generalize D t / c t = z at h3
    rw [h3, Complex.normSq_apply]
    simp
    ring
  have hL : ∀ t ∈ Z, planeDet (Complex.reCLM.smulRight (D t + ((-T' : ℝ) : ℂ) *
      (Complex.I * c t)) + Complex.imCLM.smulRight (((s₁ - s₀ : ℝ) : ℂ) * c t)) =
        (s₁ - s₀) * Complex.normSq (c t) * (-(D t / c t).im + T') := fun t ht =>
    hdet t _ (by simp) (by simp) (hZ' t ht).2.2.1
  have hpos : ∀ t ∈ Z, 0 < (s₁ - s₀) * Complex.normSq (c t) := fun t ht =>
    mul_pos (sub_pos.2 hs) (Complex.normSq_pos.2 (hZ' t ht).2.2.1)
  have hF : ∀ t ∈ Z, HasFDerivAt (fun z : ℂ => planeForm E (stripForm (κ z.re).1)
      (segmentPoint s₀ s₁ (τ - T (κ z.re).1) z.im)) (Complex.reCLM.smulRight (D t +
        ((-T' : ℝ) : ℂ) * (Complex.I * c t)) + Complex.imCLM.smulRight (((s₁ - s₀ : ℝ) : ℂ) * c t))
          (t * Complex.I) := fun t ht =>
    hasFDerivAt_planeForm_moving (κ := fun s => (κ s).1) (h := fun s => τ - T (κ s).1) (h' := -T')
      hp hp' hc hγ hξ (StripDisc.contMDiffOn_stripForm hwM.2.2.2.1) hsec
      hE hs₀ hs hs₁ (hder₀.const_sub τ) (by rw [hκ0]) (hZ' t ht).1 (hZ' t ht).2.2.1
  have hcont := continuousOn_planeForm_moving hE.continuous hs₀ hs hs₁ (S := S)
    (h := fun w => τ - T w.1) (continuous_const.sub (hG.continuous_of_isGermAt hTg))
  refine ⟨κ, _, .of_hasFDerivAt hκ0 hκc hκd hcont hZ fun t ht => ⟨(hZ' t ht).1,
      (hZ' t ht).2.1, ?_, hF t ht⟩, fun t ht => ?_⟩
  · obtain ⟨ε, hε, h1⟩ := (hZ' t ht).2.2.2
    rw [hL t ht]
    refine mul_ne_zero (hpos t ht).ne' fun h0 => hε ?_
    rw [← hheight t ε hε h1, h0, sign_zero, SignType.coe_zero]
  · obtain ⟨ε, hε, h1⟩ := (hZ' t ht).2.2.2
    rw [orientationSign, hL t ht, sign_mul, sign_pos (hpos t ht), one_mul]
    obtain ⟨h, g, hh, hg, hs⟩ := id h1
    rcases hs.eq_one_or with rfl | rfl | rfl
    · rw [hheight t 1 hε h1, movingHitSign, if_pos h1]
    · have h2 : ¬HasMovingHitSign o J φ G T E (segmentPoint s₀ s₁ (τ - T w.1) t) w.1 1 :=
        fun h2 => by
        have := (hheight t _ hε h1).symm.trans (hheight t 1 one_ne_zero h2)
        norm_num at this
      rw [hheight t _ hε h1, movingHitSign, if_neg h2, if_pos h1]
    · exact absurd rfl hε

/-- A disc meets finitely many zeros of a function on a segment where these are simple. -/
theorem finite_setOf_planeForm_eq_zero {X : Type*} [TopologicalSpace X] {E : X → ℂ}
    (hE : Continuous E) {s₀ s₁ h : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₁ < 1)
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : ∀ c ∈ Icc s₀ s₁ ×ℂ {h}, planeForm E (stripForm w) c = 0 →
      deriv (planeForm E (stripForm w)) c ≠ 0) :
    {c ∈ Icc s₀ s₁ ×ℂ {h} | planeForm E (stripForm w) c = 0}.Finite := by
  refine finite_setOf_eq_zero (isCompact_Icc.reProdIm isCompact_singleton) ?_ hw
  exact hE.comp_continuousOn ((StripDisc.continuousOn_stripForm w).comp
    Complex.equivRealProdCLM.continuous.continuousOn fun c hc => ⟨⟨hs₀.le.trans hc.1.1,
      hc.1.2.trans hs₁.le⟩, mem_univ _⟩)

/-- **The hits of a disc.**  Let a disc of a set cut out by conditions meet the zeros of `E` on the
moving segment only with signs, and not at its ends.  Then it meets them finitely often, and the
path of `E` along the segment passes the origin with these signs. -/
theorem IsCutOut.exists_isPassage_movingHits (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hTg : ∀ w ∈ S, ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun w _ => T w) w) (w : S)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hhit : ∀ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w.1) c = 0 →
      deriv (planeForm E (stripForm w.1)) c ≠ 0 ∧ ∃ ε ≠ 0, HasMovingHitSign o J φ G T E c w ε)
    (h0 : planeForm E (stripForm w.1) ⟨s₀, τ - T w⟩ ≠ 0)
    (h1 : planeForm E (stripForm w.1) ⟨s₁, τ - T w⟩ ≠ 0) :
    {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w.1) c = 0}.Finite ∧
      ∃ (κ : ℝ → S) (Z : Finset ℝ) (L : ℝ → ℂ →L[ℝ] ℂ), IsPassage (positiveCoordinates o J φ G S)
        (fun u t => planeForm E (stripForm u.1) (segmentPoint s₀ s₁ (τ - T u.1) t)) w κ Z L ∧
          ∑ᶠ c ∈ {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w.1) c = 0},
            movingHitSign o J φ G T E c w.1 = ∑ t ∈ Z, orientationSign (L t) := by
  have hinj : Function.Injective (segmentPoint s₀ s₁ (τ - T w)) := fun t t' h => by
    have := congrArg Complex.re h
    simpa [segmentPoint, (sub_pos.2 hs).ne'] using this
  have hT' := finite_setOf_planeForm_eq_zero (w := w.1) (h := τ - T w) hE.continuous hs₀ hs₁
    fun c hc h2 => (hhit c hc h2).1
  have hfin : {t ∈ Icc (0 : ℝ) 1 |
      planeForm E (stripForm w.1) (segmentPoint s₀ s₁ (τ - T w) t) = 0}.Finite :=
    .of_finite_image ((image_segmentPoint hs _ fun c => planeForm E (stripForm w.1) c = 0) ▸ hT')
      hinj.injOn
  obtain ⟨κ, L, hpass, hsign⟩ := hG.exists_isPassage_moving (o := o) hp hp' hα hβ hT hJ hF h𝒥
    hreg hTg w hE (τ := τ) hs₀ hs hs₁ (fun t ht h2 => hfin.mem_toFinset.2 ⟨ht, h2⟩) fun t ht => by
      obtain ⟨ht, h2⟩ := hfin.mem_toFinset.1 ht
      refine ⟨⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, h2, hhit _
        ((image_segmentPoint hs _ fun _ => True).le (mem_image_of_mem _ ⟨ht, trivial⟩)).1 h2⟩
      · rintro rfl
        exact h0 (by simpa [segmentPoint] using h2)
      · rintro rfl
        exact h1 (by simpa [segmentPoint] using h2)
  refine ⟨hT', κ, _, L, hpass, ?_⟩
  rw [← image_segmentPoint hs, finsum_mem_image hinj.injOn,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_congr rfl fun t ht => (hsign t ht).symm

/-- **The turns at the ends.**  Let the discs of a one-manifold cut out by conditions meet the zeros
of `E` on the moving segment only with signs.  The paths of `E` along the segment converge at the
ends to paths without the origin; the turns of these, with the signs of the ends, add up to the
signed number of these zeros, which are finitely many. -/
theorem IsCutOut.sum_sign_mul_turnsBetween_moving [SecondCountableTopology X] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hTg : ∀ w ∈ S, ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun w _ => T w) w)
    {ι : Type*} [Finite ι] {e : ι → ℝ → S} (he : GLUB.IsEndSystem e) {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, GLUB.IsDirectedAt (positiveCoordinates o J φ G S) (e i) (σ i) t)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hhit : ∀ w ∈ S, ∀ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w) c = 0 →
      deriv (planeForm E (stripForm w)) c ≠ 0 ∧ ∃ ε ≠ 0, HasMovingHitSign o J φ G T E c w ε)
    {b b' : ℂ} (hb : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₀, τ - T w⟩ / b).re)
    (hb' : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₁, τ - T w⟩ / b').re) {δ : ι → ℝ → ℂ}
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ i t ≠ 0) ∧
      0 < (δ i 0 / b).re ∧ 0 < (δ i 1 / b').re ∧ TendstoUniformlyOn
        (fun t s => planeForm E (stripForm (e i t).1) (segmentPoint s₀ s₁ (τ - T (e i t).1) s))
          (δ i) atTop (Icc 0 1)) :
    {w ∈ S | ∃ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w) c = 0}.Finite ∧
    ∑ᶠ i, σ i * turnsBetween b b' (δ i) =
      ∑ᶠ w ∈ S, ∑ᶠ c ∈ {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w) c = 0},
        movingHitSign o J φ G T E c w := by
  obtain ⟨hC, hM⟩ := hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  set γ : S → ℝ → ℂ := fun w t => planeForm E (stripForm w.1) (segmentPoint s₀ s₁ (τ - T w.1) t)
  have hγ := continuousOn_planeForm_moving hE.continuous hs₀ hs hs₁ (S := S)
    (h := fun w => τ - T w.1) (continuous_const.sub (hG.continuous_of_isGermAt hTg))
  have h0 : ∀ w : S, γ w 0 = planeForm E (stripForm w.1) ⟨s₀, τ - T w.1⟩ := fun w => by
    simp [γ, segmentPoint]
  have h1 : ∀ w : S, γ w 1 = planeForm E (stripForm w.1) ⟨s₁, τ - T w.1⟩ := fun w => by
    simp [γ, segmentPoint]
  have hne : ∀ {z c : ℂ}, 0 < (z / c).re → z ≠ 0 := fun h h0 => by simp [h0] at h
  choose κ Z L hpass hsign using fun w : S => (hG.exists_isPassage_movingHits (o := o) hp hp' hα hβ
    hT hJ hF h𝒥 hreg hTg w hE hs₀ hs hs₁ (hhit w.1 w.2) (hne (hb w.1 w.2)) (hne (hb' w.1 w.2))).2
  have hZ := finite_setOf_exists_eq_zero he hM hC hγ (fun w _ => ⟨_, _, _, hpass w⟩) fun i => by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hδ i).1.norm
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hδ i).2.2.2.2 _
      (norm_pos_iff.2 ((hδ i).2.1 t₀ ht₀))] with t ht s hs h2
    have h3 := (hmin hs).trans_lt' (ht s hs)
    rw [show planeForm E (stripForm (e i t).1) (segmentPoint s₀ s₁ (τ - T (e i t).1) s) = 0 from h2,
      dist_zero_right] at h3
    exact lt_irrefl _ h3
  have h2 := SymplecticKhovanov.sum_sign_mul_turnsBetween_eq (γ := γ) he hM hC hσ hend hγ
    (fun w => by rw [h0]; exact hb w.1 w.2) (fun w => by rw [h1]; exact hb' w.1 w.2) hZ.toFinset
    (fun w hw t ht h2 => hw (hZ.mem_toFinset.2 ⟨t, ht, h2⟩)) (fun w _ => hpass w) hδ
  constructor
  · refine (hZ.image Subtype.val).subset fun w ⟨hw, c, hc, h0⟩ => ⟨⟨w, hw⟩, ?_, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (image_segmentPoint hs (τ - T w)
      fun c => planeForm E (stripForm w) c = 0).ge ⟨hc, h0⟩
    exact ⟨t, ht⟩
  rw [h2, ← finsum_set_coe_eq_finsum_mem S, finsum_congr hsign,
    finsum_eq_sum_of_support_subset _ fun w hw => ?_]
  obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h3 := (hpass w).hasFDerivAt t ht
  exact hZ.mem_toFinset.2 ⟨t, Ioo_subset_Icc_self h3.1, h3.2.1⟩

end SeidelSmith
