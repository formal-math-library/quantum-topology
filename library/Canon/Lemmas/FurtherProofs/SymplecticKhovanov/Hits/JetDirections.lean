/-
Velocities that complete the range of the linearised equation with conditions at a moving point.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Sweep
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.ConstrainedSpan
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetSections

/-!
# Discs with zeros at a moving point

Let holomorphic functions have independent differentials at a point of a holomorphic disc.  Then
some velocities complete the range of the linearised equation of the disc together with the
derivatives of these functions along the disc at that point.  The point may depend on a parameter.

## Main definitions

* `SeidelSmith.IsJetPair`: discs along which functions have zeros of given orders.

## Main results

* `SeidelSmith.IsStraightPair.exists_hasDirections`: **the velocities**.
-/

open Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open HeegaardFloer.PathCoefficients
open FloerAnalysis.GLUB (flatDeriv flatPath fibreDeriv)
open FloerAnalysis.Orientation (chartDeriv IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {κ : Type*}

/-- **Sections that vary the jets.**  Near the disc about `a` there are sections that solve the
linearised equation and along which the functions have any given derivatives. -/
theorem IsComplexOn.exists_section_cauchyJet [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : Set (ℝ × X)}
    {u : C(closedBall (0 : ℂ) 1, X)} (hR : IsComplexOn J R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hr : r.IsOver φ) (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization J) {f : κ → X → ℂ} {N : Set X}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i)) {o : κ → ℕ}
    (ho : ∀ i, o i ≤ 1) {a : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hb : ∀ z ∈ closedBall a ρ', z.re ∈ Ioo (0 : ℝ) 1 ∧
      (z.re, r.map (Complex.equivRealProdCLM z)) ∈ R ∧ r.map (Complex.equivRealProdCLM z) ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (Complex.equivRealProdCLM a))).source)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ v ∈ W, ∀ i, o i = k →
      derivAt (E := Fin d → ℂ) (f i) (r.map (Complex.equivRealProdCLM a)) v = b i)
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W) (b : κ → ℂ) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Complex.equivRealProdCLM '' ball a ρ' ∧ (∀ q, r.frame q (ζ q) ∈ W) ∧
      (∀ q ∈ Complex.equivRealProdCLM '' closedBall a ρ, r.operator J ζ =ᶠ[𝓝 q] 0) ∧
      ∀ i, cauchyJet a ρ (o i) a (planeForm id (variation (f i) r ζ)) = b i := by
  set O := Complex.equivRealProdCLM '' ball a ρ'
  have hO : IsOpen O := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball
  have haO : Complex.equivRealProdCLM '' closedBall a ρ ⊆ O :=
    image_mono (closedBall_subset_ball hρ')
  have hOR : ∀ q ∈ O, q ∈ openStrip ∧ (q.1, r.map q) ∈ R ∧
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (Complex.equivRealProdCLM a))).source := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hb z (ball_subset_closedBall hz)
    exact ⟨⟨h1, mem_univ _⟩, h2⟩
  have haK : Complex.equivRealProdCLM a ∈ Complex.equivRealProdCLM '' closedBall a ρ :=
    mem_image_of_mem _ (mem_closedBall_self hρ.le)
  obtain ⟨ζ, hζ, hc, ht, hζW, hK, hb'⟩ := hR.exists_section_jets hJ hu hr hmap hlin hf ho
    ((isCompact_closedBall a ρ).image Complex.equivRealProdCLM.continuous) hO haK haO
      (fun q hq => (hOR q hq).1) (fun q hq => (hOR q hq).2) (hRN _ (hOR _ (haO haK)).2.1) hW b
  have hts : tsupport ζ ⊆ openStrip := ht.trans fun q hq => (hOR q hq).1
  refine ⟨ζ, hζ, hc, ht, fun q => ?_, hK, fun i => ?_⟩
  · by_cases hq : q ∈ O
    · exact hWc _ _ (hOR q hq).2.2 _ (hζW q)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hq (ht h), map_zero]
      exact W.zero_mem
  · have hU : IsOpen {z : ℂ | Complex.equivRealProdCLM z ∈ O ∧
        ∀ᶠ q in 𝓝 (Complex.equivRealProdCLM z), r.operator J ζ q = 0} :=
      (hO.inter isOpen_setOfPred_eventually_nhds).preimage Complex.equivRealProdCLM.continuous
    refine (cauchyJet_eq hU
      (fun z hz => ⟨haO (mem_image_of_mem _ hz), hK _ (mem_image_of_mem _ hz)⟩)
      (fun z hz => (hR.differentiableAt_variation hJ hu hr hmap hlin
        (mem_stripSections_of_tsupport hζ hc hts) (hf i) (hOR _ hz.1).1.1 (hOR _ hz.1).2.1
          (hRN _ (hOR _ hz.1).2.1) hz.2.self_of_nhds).differentiableWithinAt)
      (mem_ball_self hρ) (ho i)).trans (hb' i)

/-- The open strip without a disc is connected. -/
theorem isPreconnected_openStrip_sdiff {a : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (ha : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1) :
    IsPreconnected (openStrip \ Complex.equivRealProdCLM '' closedBall a r) := by
  have h0 : Convex ℝ (Complex.re ⁻¹' Ioo 0 1) := (convex_Ioo 0 1).linear_preimage Complex.reLm
  have h1 : IsPreconnected (Complex.re ⁻¹' Ioo 0 1 \ {a}) :=
    MarkedSurface.isPreconnected_diff_finite h0 (fun x hx y hy _ =>
      (isOpen_Ioo.preimage Complex.continuous_re).interior_eq.symm ▸ h0.midpoint_mem hx hy)
        (finite_singleton a)
  have h2 := isPreconnected_sdiff_closedBall hr hR h1 (fun h => h.2 rfl) fun z hz =>
    ⟨ha z hz.1, hz.2⟩
  convert h2.image _ Complex.equivRealProdCLM.continuous.continuousOn
  ext q
  obtain ⟨z, rfl⟩ := Complex.equivRealProdCLM.surjective q
  have hinj := Complex.equivRealProdCLM.injective
  have h3 : Complex.equivRealProdCLM z ∈ openStrip ↔ z.re ∈ Ioo 0 1 := and_iff_left (mem_univ _)
  rw [hinj.mem_set_image, Set.mem_sdiff, hinj.mem_set_image, Set.mem_sdiff, Set.mem_sdiff, h3,
    mem_singleton_iff, mem_preimage]
  have h4 : z ∉ closedBall a r → z ≠ a := fun h h' => h (h' ▸ mem_closedBall_self hr.le)
  tauto

/-- A disc about a point of the strip, small enough for an open set of points. -/
theorem exists_closedBall {R : Set (ℝ × X)} (hR : IsOpen R) (u : C(closedBall (0 : ℂ) 1, X)) {a : ℂ}
    (ha : a.re ∈ Ioo (0 : ℝ) 1) (haR : (a.re, stripForm u (Complex.equivRealProdCLM a)) ∈ R)
    {z₀ : ℝ × ℝ} (hz₀ : Complex.equivRealProdCLM a ≠ z₀) :
    ∃ ρ > 0, ∀ b ∈ closedBall a ρ, Complex.equivRealProdCLM b ≠ z₀ ∧ b.re ∈ Ioo (0 : ℝ) 1 ∧
      (b.re, stripForm u (Complex.equivRealProdCLM b)) ∈ R ∧
        stripForm u (Complex.equivRealProdCLM b) ∈
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u (Complex.equivRealProdCLM a))).source := by
  have hcu : ContinuousAt (fun b : ℂ => stripForm u (Complex.equivRealProdCLM b)) a :=
    ((StripDisc.continuousOn_stripForm u).continuousAt (mem_of_superset
      (isOpen_openStrip.mem_nhds ⟨ha, mem_univ _⟩) TR.openStrip_subset_strip)).comp
        Complex.equivRealProdCLM.continuous.continuousAt
  obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((Complex.equivRealProdCLM.continuous.continuousAt.eventually_ne hz₀).and <|
      (Complex.continuous_re.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ha)).and <|
        ((Complex.continuous_re.continuousAt.prodMk hcu).eventually_mem (hR.mem_nhds haR)).and <|
          hcu.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) _).mem_nhds
            (mem_extChartAt_source _)))
  exact ⟨ρ, hρ, fun b hb => h hb⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}

/-- Along the disc `v.2` the functions `f i` have zeros of the orders `o i` at the point that `q`
gives for the parameter `v.1`, in the region `R`. -/
structure IsJetPair (R : Set (ℝ × X)) (f : κ → X → ℂ) (o : κ → ℕ) (q : P → ℂ)
    (v : P × C(closedBall (0 : ℂ) 1, X)) : Prop where
  re_mem : (q v.1).re ∈ Ioo (0 : ℝ) 1
  mem_region : ((q v.1).re, stripForm v.2 (Complex.equivRealProdCLM (q v.1))) ∈ R
  jet_eq_zero : ∀ i, deriv^[o i] (planeForm (f i) (stripForm v.2)) (q v.1) = 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {R : Set (ℝ × X)} {f : κ → X → ℂ} {N : Set X} {o : κ → ℕ} {q : P → ℂ}

/-- The conditions on sections vanish for these discs. -/
theorem IsJetPair.jetValue_eq_zero (hR : IsComplexOn J R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {a : ℂ}
    {r ρ : ℝ} (hr : 0 ≤ r) (ha : ∀ b ∈ closedBall a r, b.re ∈ Ioo (0 : ℝ) 1)
    {z : P × StripSections d p} (hz : z ∈ jetDomain R Φ V a r q)
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    (hsec : IsSectionOf Φ ρ z.2 w) (h : IsJetPair R f o q (z.1, w)) :
    jetValue f o Φ a r q z = 0 := by
  have h1 : ∀ b ∈ closedBall a r, stripForm w (Complex.equivRealProdCLM b) =
      Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b)) :=
    fun b hb => hsec.2 _ ⟨Ioo_subset_Icc_self (ha b hb), mem_univ _⟩
  have hU : IsOpen {b : ℂ | Complex.equivRealProdCLM b ∈
      openStrip ∩ (fun q => (q.1, stripForm w q)) ⁻¹' R} :=
    ((continuousOn_fst.prodMk ((StripDisc.continuousOn_stripForm w).mono
      TR.openStrip_subset_strip)).isOpen_inter_preimage isOpen_openStrip hR.isOpen).preimage
        Complex.equivRealProdCLM.continuous
  refine funext fun i => ((cauchyJet_congr hr fun b hb => congrArg (f i)
      (h1 b (sphere_subset_closedBall hb)).symm).trans ?_).trans (h.jet_eq_zero i)
  refine cauchyJet_eq (F := planeForm (f i) (stripForm w)) hU (fun b hb => ⟨⟨ha b hb, mem_univ _⟩,
    ?_⟩) (fun b hb => (hR.differentiableAt_planeForm hJ hw (hf i) hb.1.1 hb.2
      (hRN _ hb.2)).differentiableWithinAt) hz.1 (ho i)
  have h2 := (hz.2 _ (mem_image_of_mem _ hb)).2
  rwa [mem_preimage, ← h1 b hb] at h2

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Velocities at discs with zeros at a moving point.**  Let vertical vectors take all values of
the differentials of the functions `f i` of each order.  Then vertical velocities over an open set
complete the range of the linearised equation together with the conditions. -/
theorem IsStraightPair.exists_hasDirections [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [Fintype κ] [FiniteDimensional ℝ P] {Tα Tβ : Set X} (hT : IsStraightPair (d := d) Tα Tβ)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (h𝒥 : ∀ K ∈ 𝒥, IsTamedPath Tα Tβ K ∧ IsComplexOn K R) (hJ : J ∈ 𝒥)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) (hq : ContDiff ℝ ∞ q) {v : P × C(closedBall (0 : ℂ) 1, X)}
    (hv : IsJetPair R f o q v) {x y : X} (hu : IsDiscBetween Tα Tβ J x y v.2)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W)
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ e ∈ W, ∀ i, o i = k → derivAt (E := Fin d → ℂ) (f i)
      (stripForm v.2 (Complex.equivRealProdCLM (q v.1))) e = b i) {m : ℕ}
    (hfib : ∀ r : StripRep d X,
      r.IsOver (Quot.mk _ ⟨v.2, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) →
      (∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension v.2 (HeegaardFloer.stripPoint q)) →
      r.IsLinearization J → ∃ (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)), IsFibred p (r.operator J) Q E ∧
          ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ r.frame q e ∈ W) {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm v.2 z ≠ x ∧ stripForm v.2 z ≠ y ∧
      ∀ t, stripForm v.2 (z.1, t) = stripForm v.2 z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ W, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        ContinuousAt (coefficients Z₀ (stripForm v.2 z)) q) ∧ (∀ s q e, flatPath Z₀ s q e ∈ W) ∧
      flatPath Z₀ z.1 (stripForm v.2 z) (flatDeriv (stripForm v.2) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm v.2 z) f Z₀ (vel y J)) :
    ∃ L : LocalConditions p (κ → ℂ) Tα Tβ 𝒥 {v | IsJetPair R f o q v} x y,
      L.HasDirections vel J v := by
  obtain ⟨hJt, hR⟩ := h𝒥 J hJ
  obtain ⟨t₀, u⟩ := v
  set a := q t₀ with ha
  obtain ⟨Φ, Ψ, V', W', ρ, T, hΦ, ξ, hsec⟩ :=
    hT.exists_sectionChart hJt p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJt hp hp' hu hΦ hsec
  have hr := (hT.linearisation_eq hJt hp hp' hu hΦ hsec).1
  obtain ⟨Q, E, hQE, hQV⟩ := hfib _ hr hm hl
  -- the size of the disc
  obtain ⟨z₀, hz₀U, hz₀⟩ : (U ∩ {Complex.equivRealProdCLM a}ᶜ).Nonempty :=
    ((countable_singleton _).dense_compl ℝ).inter_open_nonempty U hU hUne
  obtain ⟨R₀, hR₀, hball⟩ := exists_closedBall (d := d) hR.isOpen u hv.re_mem hv.mem_region
    (Ne.symm hz₀)
  have hr₀ := half_pos hR₀
  have hsub : closedBall a (R₀ / 2) ⊆ closedBall a R₀ := closedBall_subset_closedBall (by linarith)
  have hre : ∀ b ∈ closedBall a (R₀ / 2), b.re ∈ Ioo (0 : ℝ) 1 := fun b hb =>
    (hball b (hsub hb)).2.1
  obtain ⟨hD, hDs, hDd⟩ := contDiffOn_jetValue (p := p) (f := f) (o := o) hp hp' hΦ.isOpen_source
    hΦ.contMDiffOn hN (fun i => (hf i).contMDiffOn) hR.isOpen hRN hq hre hr₀.le
  have hmem : (t₀, ξ) ∈ jetDomain (p := p) R Φ V' a (R₀ / 2) q := by
    refine ⟨mem_ball_self hr₀, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hbs : Complex.equivRealProdCLM b ∈ HeegaardFloer.strip :=
      ⟨Ioo_subset_Icc_self (hre b hb), mem_univ _⟩
    refine ⟨hΦ.rep_mem_source hsec hbs, ?_⟩
    rw [mem_preimage, ← hsec.2 _ hbs]
    exact (hball b (hsub hb)).2.2.1
  refine ⟨⟨Φ, Ψ, V', W', ρ, T, hΦ, jetValue f o Φ a (R₀ / 2) q, _, hD, hDs,
    fun K hK z hz w hw hdw hwz => IsJetPair.jetValue_eq_zero (h𝒥 K hK).2 (h𝒥 K hK).1.1 hRN hf ho
      hr₀.le hre hz hdw.isHolomorphicDisk hwz hw⟩, ξ, hsec, hmem, ?_⟩
  let Λ : StripSections d p →L[ℝ] κ → ℂ :=
    (fderiv ℝ (jetValue f o Φ a (R₀ / 2) q) (t₀, ξ)).comp (ContinuousLinearMap.inr ℝ P _)
  have hΛ : ∀ η, Λ η = _ := fun η => hDd (t₀, ξ) hmem η
  have hK := (isCompact_closedBall a (R₀ / 2)).image Complex.equivRealProdCLM.continuous
  refine hT.exists_constrained_directions hJt hfred hp hp' hu hΦ hsec (V := fun _ => W) hQE hQV
    (Λ := Λ) (Ω := openStrip \ Complex.equivRealProdCLM '' closedBall a (R₀ / 2))
    (isOpen_openStrip.sdiff hK.isClosed) ?_ sdiff_subset ?_ ?_
    (U := U \ Complex.equivRealProdCLM '' closedBall a (R₀ / 2)) (hU.sdiff hK.isClosed) ?_ ?_
      (fun z hz => hinj z hz.1) fun z hz => hvel z hz.1
  · exact isPreconnected_openStrip_sdiff hr₀ (half_lt_self hR₀) fun b hb => (hball b hb).2.1
  · intro η h1
    rw [hΛ]
    refine funext fun i => (cauchyJet_congr (G := 0) hr₀.le fun b hb => ?_).trans
      (by simp [cauchyJet, circleIntegral])
    beta_reduce
    rw [h1 _ fun h => h.2 (mem_image_of_mem _ (sphere_subset_closedBall hb)), map_zero]
    exact map_zero (derivAt (f i) _)
  · intro b
    have hmap : ∀ q ∈ openStrip, (Transverse.chartRep Φ J (CR.rep ξ)).map q = stripForm u q :=
      fun q hq => (hsec.2 q (TR.openStrip_subset_strip hq)).symm
    have has := hmap (Complex.equivRealProdCLM a) ⟨hv.re_mem, mem_univ _⟩
    obtain ⟨ζ, h1, h2, h3, h4, h5, h6⟩ := hR.exists_section_cauchyJet hJt.1 hu.isHolomorphicDisk hr
      hm hl hf ho hr₀ (half_lt_self hR₀) hRN (fun z hz => by
        obtain ⟨-, h1, h2⟩ := hball z hz
        rw [hmap (Complex.equivRealProdCLM z) ⟨h1, mem_univ _⟩, has]
        exact ⟨h1, h2⟩) (has ▸ hW) hWc b
    refine ⟨ζ, h1, h2, h3.trans ?_, fun q _ => h4 q, TR.ae_mem_openStrip.mono fun q hq hqΩ =>
      (h5 q ?_).self_of_nhds, fun η hη => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hball z (ball_subset_closedBall hz)).2.1, mem_univ _⟩
    · by_contra h
      exact hqΩ ⟨hq, h⟩
    · rw [hΛ, hη]
      exact funext h6
  · refine ⟨z₀, hz₀U, ?_⟩
    rintro ⟨b, hb, h⟩
    exact (hball b (hsub hb)).1 h
  · exact fun z hz => ⟨hUs hz.1, hz.2⟩

end SeidelSmith
