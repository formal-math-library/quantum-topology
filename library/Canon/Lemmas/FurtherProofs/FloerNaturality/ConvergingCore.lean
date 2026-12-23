/-
The triangle to which triangles of converging families converge off points of concentration.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.CoreLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts

/-!
# The core of the limit for converging families

Let families over the triangle converge.  Maps of the disc of bounded Dirichlet integral in the
charts that solve the equations of these families on parts exhausting the punctured triangle have
a subsequence that converges, off finitely many points of concentration in each of three regions
that cover it, to a holomorphic triangle of the limit family.  For one family this is
`FloerAnalysis.MultiAnalyticData.exists_subseq_core_limit`.

## Main results

* `FurtherProofs.FloerNaturality.exists_subseq_core_limit_of_tendsto`: the triangle.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℕ → ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {Jab' Jbc' Jac' : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (Jab n) (Jbc n) (Jac n) T (K n))
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab' Jbc' Jac' T J)
  (hKJ : Tendsto K atTop (𝓝 J))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

set_option maxHeartbeats 1600000 in
include hij hjl hil hK hfam hKJ he in
/-- **The triangle of the limit.**  Maps of the disc with Dirichlet integral at most `A` in the
charts, which solve the equations of converging families on parts of the domains that exhaust
them, have a subsequence that converges, off points of concentration in the three regions, to a
holomorphic triangle of the limit family. -/
theorem exists_subseq_core_limit_of_tendsto
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {E₁ E₂ : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => K n (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ E₂ n)
        (cornerForm (-I) (diskExtension (u n))))
    (hexh₁ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ≠ 0 → ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ E₁ n)
    {c : ℝ} (hexh₂ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 < -c → ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ E₂ n)
    {A : ℝ}
    (hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₂ : ∀ n,
      dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    {ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε →
      (turnCoord I p).2 < -c) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (q : ℝ)
      (B₁ B₂ B₃ : Set (ℝ × ℝ)), 0 < q ∧ StrictMono φ ∧
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
        (lowerDomain ∩ {p | ε < dist p 0}) q B₁ (e ∘ cornerForm 1 (diskExtension U)) ∧
      IsPartLimit (fun n => e ∘ cornerForm (-I) (diskExtension (u (φ n))))
        {p | p.2 < -c} q B₂ (e ∘ cornerForm (-I) (diskExtension U)) ∧
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
        (upperDomain ∩ {p | ε < dist p 0}) q B₃ (e ∘ cornerForm 1 (diskExtension U)) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set D₁ := lowerDomain ∩ {p : ℝ × ℝ | ε < dist p 0} with hD₁
  set D₂ := {p : ℝ × ℝ | p.2 < -c} with hD₂
  set D₃ := upperDomain ∩ {p : ℝ × ℝ | ε < dist p 0} with hD₃
  have hO : IsOpen {p : ℝ × ℝ | ε < dist p 0} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hD₁o : IsOpen D₁ := isOpen_lowerDomain.inter hO
  have hD₂o : IsOpen D₂ := isOpen_lt continuous_snd continuous_const
  have hD₃o : IsOpen D₃ := isOpen_upperDomain.inter hO
  have hD₂c : D₂ ⊆ cornerDomain := fun p (hp : p.2 < -c) => show p.2 < 0 by linarith
  -- the families as one compact family
  have hcpt := isCompact_iff_compactSpace.1 hKJ.isCompact_insert_range
  let ι := ↥(insert J (range K))
  let κ : ℕ → ι := fun n => ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩
  let κ' : ι := ⟨J, mem_insert _ _⟩
  have hpaths : ∀ o : ι, ∃ P₁ P₂ P₃, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam⟩, ⟨_, _, _, hK n⟩]
  choose P₁ P₂ P₃ hP using hpaths
  obtain ⟨F₁, hF₁, hF₁eq⟩ := Δ.exists_structureFamily continuous_subtype_val hP hε
  obtain ⟨F₂, hF₂, hF₂eq⟩ := Δ.exists_structureFamily_corner continuous_subtype_val hP
    (half_pos hc)
  have hF₁' : ∀ o : ι, ∀ p ∈ {p : ℝ × ℝ | ε < dist p 0} ∩ S,
      F₁ o p = o.1 (discChart 1 (p.1 + p.2 * I)) := fun o p hp => hF₁eq o p hp.2 hp.1
  have hF₂' : ∀ o : ι, ∀ p ∈ D₂ ∩ S,
      F₂ o p = o.1 (discChart (-I) (p.1 + p.2 * I)) := fun o p hp => by
    have hpc : p.2 < -c := hp.1
    have hd : ∀ a : ℝ, c / 2 < dist p (a, 0) := fun a => by
      refine lt_of_lt_of_le ?_ (le_max_right (dist p.1 a) (dist p.2 0))
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    exact hF₂eq o p hp.2 (hd 0) (hd 1) (by linarith)
  have hinf : ∀ {t₀ : ℝ} {O : Set (ℝ × ℝ)}, IsOpen O → ((1 / 2 : ℝ), t₀) ∈ O →
      (O ∩ S).Infinite := fun {t₀ O} hOo hmem =>
    infinite_of_mem_nhds _ (inter_mem (hOo.mem_nhds hmem)
      (Icc_prod_univ_mem_nhds ⟨by norm_num, mem_univ _⟩))
  have hpt₁ : ∀ z ∈ S, z ≠ 0 → discChart 1 (z.1 + z.2 * I) ∈ puncturedTriangle := fun z hz h0 =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem hz)), by
      rw [discChart, one_mul]
      exact stripMap_notMem_vertices (re_coord_mem hz) fun h => h0
        (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))⟩
  -- one structure family on each region
  have key : ∀ {Tz To : Set (SymmetricProductSpace D.Surface D.d)},
      IsStripTarget (E := Fin D.d → ℂ) Tz To e → ∀ (r : ℂ) {Dm : ℕ → Set (ℝ × ℝ)}
      {O : Set (ℝ × ℝ)}, IsOpen O → (O ∩ S).Infinite →
      (∀ z ∈ O ∩ S, discChart r (z.1 + z.2 * I) ∈ puncturedTriangle) →
      (∀ z ∈ O ∩ S, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ Dm n) →
      ∀ {F : ι → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p},
      IsStructureFamily Tz To F →
      (∀ o : ι, ∀ p ∈ O ∩ S, F o p = o.1 (discChart r (p.1 + p.2 * I))) →
      (∀ n, IsStripSolution Tz To (fun p => K n (discChart r (p.1 + p.2 * I))) (Dm n)
        (cornerForm r (diskExtension (u n)))) →
      (∀ n, dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A) →
      ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ (q : ℝ) (χ : ℕ → ℕ) (B : Set (ℝ × ℝ))
        (w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d), 0 < q ∧ StrictMono χ ∧
        IsStripSolution Tz To (fun p => J (discChart r (p.1 + p.2 * I))) O w ∧
        IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ (χ n))))) O q B (e ∘ w) ∧
        ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
          ENNReal.ofReal A := by
    intro Tz To hT r Dm O hOo hOinf hpt hexh F hF hFeq hs hA φ hφ
    have hsub : ∀ p, p ∈ O ∩ Ioo (0 : ℝ) 1 ×ˢ univ → p ∈ O ∩ S := fun p hp =>
      ⟨hp.1, Ioo_subset_Icc_self hp.2.1, mem_univ _⟩
    obtain ⟨q, χ, B, w, hq, hχ, hBf, hBS, hw, hval, hder, hconc, hquiet, hwA⟩ :=
      hT.exists_subseq_removed_on hOo hOinf hF (m := fun n => κ (φ n)) (m' := κ')
      (fun x z hz y hy => by
        have h := (Δ.tendsto_chartCoeff_triangles hK hfam hKJ x
          (g := fun w : ℝ × ℝ => discChart r (w.1 + w.2 * I)) (hpt z hz) hy).comp
          ((hφ.comp tendsto_fst).prodMk tendsto_snd)
        simp only [chartCoeff, hFeq _ z hz]
        exact h)
      (v := fun n => cornerForm r (diskExtension (u (φ n)))) (D' := fun n => Dm (φ n) ∩ O)
      (fun n => ⟨(hs (φ n)).isOpen.inter hOo,
        (hs (φ n)).contMDiffOn.mono (inter_subset_inter_left _ inter_subset_left),
        fun z hz => by
          rw [hFeq _ z (hsub z ⟨hz.1.2, hz.2⟩)]
          exact (hs (φ n)).equation z ⟨hz.1.1, hz.2⟩,
        fun t ht => (hs (φ n)).edge_zero t ht.1, fun t ht => (hs (φ n)).edge_one t ht.1⟩)
      (fun z hz => by
        obtain ⟨r₁, hr₁, hev⟩ := hexh z hz
        obtain ⟨r₂, hr₂, hO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hOo.mem_nhds hz.1)
        exact ⟨min r₁ r₂, lt_min hr₁ hr₂, (hφ.eventually hev).mono fun n hn => subset_inter
          ((closedBall_subset_closedBall (min_le_left _ _)).trans hn)
          ((closedBall_subset_closedBall (min_le_right _ _)).trans hO)⟩)
      (fun n => hA (φ n))
    refine ⟨q, χ, B, w, hq, hχ, ⟨hw.isOpen, hw.contMDiffOn, fun z hz => ?_, hw.edge_zero,
      hw.edge_one⟩, ⟨hBf, hBS, hval, hder, hconc, hquiet⟩, hwA⟩
    have h := hw.equation z hz
    rw [hFeq _ z (hsub z hz)] at h
    exact h
  have hexh : ∀ {U : Set (ℝ × ℝ)}, IsOpen U → ∀ {E : ℕ → Set (ℝ × ℝ)} {z : ℝ × ℝ}, z ∈ U →
      (∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ E n) →
      ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ U ∩ E n := fun {U} hU {E z} hz ⟨r, hr, hev⟩ => by
    obtain ⟨r', hr', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
    exact ⟨min r r', lt_min hr hr', hev.mono fun n hn => subset_inter
      ((closedBall_subset_closedBall (min_le_right _ _)).trans hsub)
      ((closedBall_subset_closedBall (min_le_left _ _)).trans hn)⟩
  have hfar : ∀ {t : ℝ}, ε < |t| → ((1 / 2 : ℝ), t) ∈ {p : ℝ × ℝ | ε < dist p 0} :=
    fun {t} ht => lt_of_lt_of_le ht (by
      refine le_trans ?_ (le_max_right (dist (1 / 2 : ℝ) 0) (dist t 0))
      rw [Real.dist_eq, sub_zero])
  obtain ⟨q₃, χ₃, B₃, w₃, hq₃, hχ₃, hw₃, hl₃, hwA₃⟩ := key (he i l hil) 1 hD₃o
    (hinf hD₃o (t₀ := 1) ⟨Or.inr one_pos, hfar (by simpa using hε1)⟩)
    (fun z hz => hpt₁ z hz.2 (dist_pos.1 (hε.trans hz.1.2)))
    (fun z hz => hexh isOpen_upperDomain hz.1.1 (hexh₁ z hz.2
      (dist_pos.1 (hε.trans hz.1.2))))
    (hF₁ l i) (fun o p hp => hF₁' o p ⟨hp.1.2, hp.2⟩) (fun n => (hsol n).1) hA₁ id tendsto_id
  obtain ⟨q₁, χ₁, B₁, w₁, hq₁, hχ₁, hw₁, hl₁, hwA₁⟩ := key (he i j hij) 1 hD₁o
    (hinf hD₁o (t₀ := -1) ⟨Or.inr (show (-1 : ℝ) < 0 by norm_num),
      hfar (by simpa using hε1)⟩)
    (fun z hz => hpt₁ z hz.2 (dist_pos.1 (hε.trans hz.1.2)))
    (fun z hz => hexh isOpen_lowerDomain hz.1.1 (hexh₁ z hz.2
      (dist_pos.1 (hε.trans hz.1.2))))
    (hF₁ j i) (fun o p hp => hF₁' o p ⟨hp.1.2, hp.2⟩) (fun n => (hsol n).2.1) hA₁ χ₃
    hχ₃.tendsto_atTop
  obtain ⟨q₂, χ₂, B₂, w₂, hq₂, hχ₂, hw₂, hl₂, hwA₂⟩ := key (he j l hjl) (-I) hD₂o
    (hinf hD₂o (t₀ := -c - 1) (show -c - 1 < -c by linarith))
    (fun z hz => ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) (re_coord_mem hz.2)),
      discChart_notMem_vertices (re_coord_mem hz.2) (by rw [im_coord]; exact hD₂c hz.1)⟩)
    (fun z hz => hexh isOpen_cornerDomain (hD₂c hz.1) (hexh₂ z hz.2 hz.1))
    (hF₂ l j) hF₂' (fun n => (hsol n).2.2) hA₂ (fun n => χ₃ (χ₁ n))
    (hχ₃.comp hχ₁).tendsto_atTop
  set φ : ℕ → ℕ := fun n => χ₃ (χ₁ (χ₂ n)) with hφdef
  have hφ : StrictMono φ := hχ₃.comp (hχ₁.comp hχ₂)
  set q := min q₁ (min q₂ q₃) with hqdef
  have hP₃ : IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n)))) D₃ q B₃ (e ∘ w₃) :=
    hl₃.comp_subseq (hχ₁.comp hχ₂) ((min_le_right _ _).trans (min_le_right _ _))
  have hP₁ : IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n)))) D₁ q B₁ (e ∘ w₁) :=
    hl₁.comp_subseq hχ₂ (min_le_left _ _)
  have hP₂ : IsPartLimit (fun n => e ∘ cornerForm (-I) (diskExtension (u (φ n)))) D₂ q B₂
      (e ∘ w₂) := hl₂.comp_subseq strictMono_id ((min_le_right _ _).trans (min_le_left _ _))
  have hec : Continuous e := (he i j hij).isClosedEmbedding.continuous
  have hinj : Function.Injective e := (he i j hij).isClosedEmbedding.injective
  -- the two limits of the strip agree
  have h31 : EqOn (e ∘ w₃) (e ∘ w₁) ((D₃ ∩ D₁) ∩ S) := by
    refine eqOn_of_tendsto_off_finite (hD₃o.inter hD₁o)
      (hec.comp_continuousOn (hw₃.contMDiffOn.continuousOn.mono
        (inter_subset_inter_left _ inter_subset_left)))
      (hec.comp_continuousOn (hw₁.contMDiffOn.continuousOn.mono
        (inter_subset_inter_left _ inter_subset_right))) (hP₃.finite.union hP₁.finite)
      (fun z hz => hP₃.tendsto.tendsto_at ⟨⟨hz.1.1.1, hz.1.2⟩, fun h => hz.2 (Or.inl h)⟩)
      (fun z hz => hP₁.tendsto.tendsto_at ⟨⟨hz.1.1.2, hz.1.2⟩, fun h => hz.2 (Or.inr h)⟩)
  -- the map of the punctured strip
  set f : ℝ × ℝ → SymmetricProductSpace D.Surface D.d := fun p =>
    if ε < dist p 0 then (if p ∈ upperDomain then w₃ p else w₁ p) else w₂ (turnCoord I p) with hf
  have hf₃ : EqOn f w₃ (D₃ ∩ S) := fun p hp => by
    have hd : ε < dist p 0 := hp.1.2
    simp only [hf, if_pos hd, if_pos hp.1.1]
  have hf₁ : EqOn f w₁ (D₁ ∩ S) := fun p hp => by
    have hd : ε < dist p 0 := hp.1.2
    by_cases hu : p ∈ upperDomain
    · simp only [hf, if_pos hd, if_pos hu]
      exact hinj (h31 ⟨⟨⟨hu, hp.1.2⟩, hp.1⟩, hp.2⟩)
    · simp only [hf, if_pos hd, if_neg hu]
  set Ψ : ℝ × ℝ → ℝ × ℝ := turnCoord (-I) with hΨ
  have hΨc : ContinuousOn Ψ (cornerDomain ∩ S) :=
    continuousWithinAt_turnCoord (by simp) inter_subset_right
      fun p hp => (turnCoord_neg_I_spec hp).2.2.2.1
  have hcf : ∀ (g : ℂ → SymmetricProductSpace D.Surface D.d) {p : ℝ × ℝ},
      p ∈ cornerDomain ∩ S → cornerForm (-I) g p = cornerForm 1 g (Ψ p) := fun g p hp =>
    congrArg g (turnCoord_neg_I_spec hp).2.2.1.symm
  -- the limit at the corner is the same map
  have hf₂ : ∀ p ∈ D₂ ∩ S, f (Ψ p) = w₂ p := by
    intro p hp
    have hpc : p ∈ cornerDomain ∩ S := ⟨hD₂c hp.1, hp.2⟩
    obtain ⟨hΨS, hΨ0, -, -, hΦΨ⟩ := turnCoord_neg_I_spec hpc
    by_cases hd : ε < dist (Ψ p) 0
    swap
    · simp only [hf, hΨ] at hd ⊢
      rw [if_neg hd, hΦΨ]
    obtain ⟨O, hOo, hOeq⟩ := continuousOn_iff'.1 hΨc _ hO
    have hmem : ∀ {z}, z ∈ (D₂ ∩ O) ∩ S → z ∈ cornerDomain ∩ S ∧ ε < dist (Ψ z) 0 := by
      intro z hz
      have hzc : z ∈ cornerDomain ∩ S := ⟨hD₂c hz.1.1, hz.2⟩
      exact ⟨hzc, (hOeq.symm.subset ⟨hz.1.2, hzc⟩).1⟩
    have hfc : ContinuousOn f ({p | ε < dist p 0} ∩ (S \ {0})) := by
      intro z hz
      rcases mem_upperDomain_or_lowerDomain hz.2.1 hz.2.2 with hu | hl
      · refine (((hw₃.contMDiffOn.continuousOn z ⟨⟨hu, hz.1⟩, hz.2.1⟩).congr hf₃
          (hf₃ ⟨⟨hu, hz.1⟩, hz.2.1⟩)).mono_of_mem_nhdsWithin ?_)
        exact inter_mem (nhdsWithin_le_nhds (hD₃o.mem_nhds ⟨hu, hz.1⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2.1)
      · refine (((hw₁.contMDiffOn.continuousOn z ⟨⟨hl, hz.1⟩, hz.2.1⟩).congr hf₁
          (hf₁ ⟨⟨hl, hz.1⟩, hz.2.1⟩)).mono_of_mem_nhdsWithin ?_)
        exact inter_mem (nhdsWithin_le_nhds (hD₁o.mem_nhds ⟨hl, hz.1⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2.1)
    have hmaps : MapsTo Ψ ((D₂ ∩ O) ∩ S) ({p | ε < dist p 0} ∩ (S \ {0})) := fun z hz =>
      ⟨(hmem hz).2, (turnCoord_neg_I_spec (hmem hz).1).1, (turnCoord_neg_I_spec (hmem hz).1).2.1⟩
    have hfin : {z ∈ (D₂ ∩ O) ∩ S | Ψ z ∈ B₁ ∪ B₃}.Finite := by
      refine Set.Finite.of_finite_image ((hP₁.finite.union hP₃.finite).subset ?_) ?_ (f := Ψ)
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      · intro z hz z' hz' h
        have h1 := (turnCoord_neg_I_spec (hmem hz.1).1).2.2.2.2
        have h2 := (turnCoord_neg_I_spec (hmem hz'.1).1).2.2.2.2
        rw [hΨ] at h
        rw [← h1, h, h2]
    refine hinj ((eqOn_of_tendsto_off_finite (g := fun z => e (f (Ψ z))) (g' := e ∘ w₂)
      (f := fun n => e ∘ cornerForm (-I) (diskExtension (u (φ n)))) (hD₂o.inter hOo)
      (hec.comp_continuousOn (hfc.comp (hΨc.mono fun z hz => (hmem hz).1) hmaps))
      (hec.comp_continuousOn (hw₂.contMDiffOn.continuousOn.mono
        (inter_subset_inter_left _ inter_subset_left)))
      (hP₂.finite.union hfin) ?_ ?_) ⟨⟨hp.1, (hOeq.subset ⟨hd, hpc⟩).1⟩, hp.2⟩)
    · intro z hz
      obtain ⟨hzc, hzd⟩ := hmem hz.1
      obtain ⟨hzS, hz0⟩ : Ψ z ∈ S ∧ Ψ z ≠ 0 :=
        ⟨(turnCoord_neg_I_spec hzc).1, (turnCoord_neg_I_spec hzc).2.1⟩
      have hzB : Ψ z ∉ B₁ ∪ B₃ := fun h => hz.2 (Or.inr ⟨hz.1, h⟩)
      simp only [Function.comp_apply, hcf _ hzc]
      rcases mem_upperDomain_or_lowerDomain hzS hz0 with hu | hl
      · rw [hf₃ ⟨⟨hu, hzd⟩, hzS⟩]
        exact hP₃.tendsto.tendsto_at ⟨⟨⟨hu, hzd⟩, hzS⟩, fun h => hzB (Or.inr h)⟩
      · rw [hf₁ ⟨⟨hl, hzd⟩, hzS⟩]
        exact hP₁.tendsto.tendsto_at ⟨⟨⟨hl, hzd⟩, hzS⟩, fun h => hzB (Or.inl h)⟩
    · exact fun z hz => hP₂.tendsto.tendsto_at ⟨⟨hz.1.1.1, hz.1.2⟩, fun h => hz.2 (Or.inl h)⟩
  -- continuity near the puncture
  have hfΦ : ∀ p ∈ S, p ≠ 0 → p ≠ (1, 0) → (turnCoord I p).2 < -c →
      f p = w₂ (turnCoord I p) := fun p hp h0 h1 hlt => by
    obtain ⟨hΦS, -, -, hΨΦ⟩ := turnCoord_I_spec hp h0 h1
    have h := hf₂ _ ⟨hlt, hΦS⟩
    rwa [hΨ, hΨΦ] at h
  have hne1 : ∀ p : ℝ × ℝ, dist p 0 ≤ ε → p ≠ (1, 0) := fun p hd h => by
    rw [h, Prod.dist_eq] at hd
    norm_num at hd
    linarith
  have hfcont : ContinuousOn f (S \ {0}) := by
    intro p hp
    by_cases hd : ε < dist p 0
    · rcases mem_upperDomain_or_lowerDomain hp.1 hp.2 with hu | hl
      · refine ((hw₃.contMDiffOn.continuousOn p ⟨⟨hu, hd⟩, hp.1⟩).congr hf₃
          (hf₃ ⟨⟨hu, hd⟩, hp.1⟩)).mono_of_mem_nhdsWithin ?_
        exact inter_mem (nhdsWithin_le_nhds (hD₃o.mem_nhds ⟨hu, hd⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.1)
      · refine ((hw₁.contMDiffOn.continuousOn p ⟨⟨hl, hd⟩, hp.1⟩).congr hf₁
          (hf₁ ⟨⟨hl, hd⟩, hp.1⟩)).mono_of_mem_nhdsWithin ?_
        exact inter_mem (nhdsWithin_le_nhds (hD₁o.mem_nhds ⟨hl, hd⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.1)
    · set M : Set (ℝ × ℝ) := S \ {0, (1, 0)}
      have hMsub : M ⊆ S := sdiff_subset
      have hM : ∀ y ∈ M, y ≠ 0 ∧ y ≠ (1, 0) := fun y hy =>
        ⟨fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
      have hΦc : ContinuousOn (turnCoord I) M := continuousWithinAt_turnCoord (by simp) hMsub
        fun y hy => (turnCoord_I_spec hy.1 (hM y hy).1 (hM y hy).2).2.2.1
      have hp1 := hne1 p (not_lt.1 hd)
      have hpM : p ∈ M := ⟨hp.1, fun h => h.elim hp.2 hp1⟩
      have hlt := hεc p hp.1 hp.2 (not_lt.1 hd)
      obtain ⟨O, hOo, hOeq⟩ := continuousOn_iff'.1 hΦc _ hD₂o
      have hmaps : MapsTo (turnCoord I) (O ∩ M) (D₂ ∩ S) := fun y hy =>
        ⟨(hOeq.symm.subset hy).1, (turnCoord_I_spec hy.2.1 (hM y hy.2).1 (hM y hy.2).2).1⟩
      have hpO : p ∈ O ∩ M := hOeq.subset ⟨hlt, hpM⟩
      have hcomp := hw₂.contMDiffOn.continuousOn.comp (hΦc.mono inter_subset_right) hmaps
      have heq : EqOn f (w₂ ∘ turnCoord I) (O ∩ M) := fun y hy =>
        hfΦ y hy.2.1 (hM y hy.2).1 (hM y hy.2).2 (hmaps hy).1
      refine ((hcomp p hpO).congr heq (heq hpO)).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (hOo.mem_nhds hpO.1), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp1)] with y hyO hy hy1
      exact ⟨hyO, hy.1, fun h => h.elim hy.2 hy1⟩
  -- the three ends
  have hdist : ∀ {z y : ℝ × ℝ}, y ∈ closedBall z 1 → |y.2 - z.2| ≤ 1 := fun hy =>
    (le_max_right _ _).trans (mem_closedBall.1 hy)
  have hOmem : ∀ {y : ℝ × ℝ}, ε < |y.2| → ε < dist y 0 := fun hy =>
    lt_of_lt_of_le hy (le_trans (by simp) (le_max_right _ _))
  have hwin₁ : ∀ z ∈ S, ε + 2 ≤ -1 * z.2 → closedBall z 1 ⊆ D₁ := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).2
    exact ⟨Or.inr (show y.2 < 0 by linarith), hOmem (by rw [abs_of_neg (by linarith)]; linarith)⟩
  have hwin₃ : ∀ z ∈ S, ε + 2 ≤ 1 * z.2 → closedBall z 1 ⊆ D₃ := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).1
    exact ⟨Or.inr (show 0 < y.2 by linarith), hOmem (by rw [abs_of_pos (by linarith)]; linarith)⟩
  have hwin₂ : ∀ z ∈ S, c + 2 ≤ -1 * z.2 → closedBall z 1 ⊆ D₂ := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).2
    show y.2 < -c
    linarith
  have hend : ∀ {Tz To : Set (SymmetricProductSpace D.Surface D.d)},
      IsStripTarget (E := Fin D.d → ℂ) Tz To e →
      ∀ {F : ι → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p},
      IsStructureFamily Tz To F →
      ∀ {r : ℂ} {O : Set (ℝ × ℝ)} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      IsStripSolution Tz To (fun p => J (discChart r (p.1 + p.2 * I))) O w →
      (∀ o : ι, ∀ p ∈ O ∩ S, F o p = o.1 (discChart r (p.1 + p.2 * I))) →
      ∀ {σ R : ℝ}, σ = 1 ∨ σ = -1 → (∀ z ∈ S, R ≤ σ * z.2 → closedBall z 1 ⊆ O) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
          ENNReal.ofReal A →
      ∃ p ∈ Tz ∩ To, ∀ ε' > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
        dist (e (w z)) (e p) < ε' := by
    intro Tz To hT F hF r O w hw hFeq σ R hσ hwin hwA
    have hw' : IsStripSolution Tz To (F κ') O w := ⟨hw.isOpen, hw.contMDiffOn, fun z hz => by
      rw [hFeq _ z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩]
      exact hw.equation z hz, hw.edge_zero, hw.edge_one⟩
    refine hT.exists_end_of_finite hF hw' hσ hwin (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (lintegral_mono_set (s := Ioo (0 : ℝ) 1 ×ˢ halfLine σ R)
        (t := Ioo (0 : ℝ) 1 ×ˢ univ ∩ O) fun z hz => ⟨⟨hz.1, mem_univ _⟩, ?_⟩) hwA))
    exact hwin z ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ hz.2 (mem_closedBall_self zero_le_one)
  obtain ⟨x', hx', hendx⟩ := hend (he i j hij) (hF₁ j i) hw₁ (fun o p hp => hF₁' o p ⟨hp.1.2, hp.2⟩)
    (Or.inr rfl) hwin₁ hwA₁
  obtain ⟨y', hy', hendy⟩ := hend (he j l hjl) (hF₂ l j) hw₂ hF₂' (Or.inr rfl) hwin₂ hwA₂
  obtain ⟨v', hv', hendv⟩ := hend (he i l hil) (hF₁ l i) hw₃ (fun o p hp => hF₁' o p ⟨hp.1.2, hp.2⟩)
    (Or.inl rfl) hwin₃ hwA₃
  -- the triangle
  set g : ℂ → SymmetricProductSpace D.Surface D.d := fun w => f (w.re, w.im) with hg
  have hto : ∀ {α : Type} {F' : Filter α} {h : α → SymmetricProductSpace D.Surface D.d}
      {p : SymmetricProductSpace D.Surface D.d},
      (∀ ε' > 0, ∀ᶠ a in F', dist (e (h a)) (e p) < ε') → Tendsto h F' (𝓝 p) := fun hh => by
    rw [(he i j hij).isClosedEmbedding.isEmbedding.tendsto_nhds_iff]
    exact Metric.tendsto_nhds.2 hh
  have hre : ∀ {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 → (w.re, w.im) ∈ S := fun h => ⟨h, mem_univ _⟩
  have hgx : Tendsto g (comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 x') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendx ε' hε'
      refine (mem_inf_of_inter (preimage_mem_comap (Iic_mem_atBot (-max R' (ε + 2))))
        (mem_principal_self _) ?_)
      rintro w ⟨hw, hwre⟩
      have hw' : max R' (ε + 2) ≤ -1 * w.im := by
        have : w.im ≤ -max R' (ε + 2) := hw
        linarith
      simp only [mem_ofPred_eq, hg]
      rw [hf₁ ⟨hwin₁ _ (hre hwre) ((le_max_right _ _).trans hw')
        (mem_closedBall_self zero_le_one), hre hwre⟩]
      exact hR' (w.re, w.im) ⟨hwre, (le_max_left _ _).trans hw'⟩
  have hgv : Tendsto g (comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 v') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendv ε' hε'
      refine (mem_inf_of_inter (preimage_mem_comap (Ici_mem_atTop (max R' (ε + 2))))
        (mem_principal_self _) ?_)
      rintro w ⟨hw, hwre⟩
      have hw' : max R' (ε + 2) ≤ 1 * w.im := by rw [one_mul]; exact hw
      simp only [mem_ofPred_eq, hg]
      rw [hf₃ ⟨hwin₃ _ (hre hwre) ((le_max_right _ _).trans hw')
        (mem_closedBall_self zero_le_one), hre hwre⟩]
      exact hR' (w.re, w.im) ⟨hwre, (le_max_left _ _).trans hw'⟩
  have hpair : Continuous fun w : ℂ => (w.re, w.im) := continuous_re.prodMk continuous_im
  have hpne : ∀ {w : ℂ}, w ∈ ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0} : Set ℂ) →
      (w.re, w.im) ∈ S \ {0} := fun hw =>
    ⟨hre hw.1, fun h => hw.2 (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hgy : Tendsto g (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 y') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendy ε' hε'
      have h0 : Tendsto (fun w : ℂ => (w.re, w.im))
          (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝[S \ {0}] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(hpair.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw => hpne hw⟩
      filter_upwards [h0.eventually (eventually_turnCoord_I_lt (-max R' c)),
        h0.eventually (eventually_nhdsWithin_of_eventually_nhds
          (closedBall_mem_nhds (0 : ℝ × ℝ) hε)), self_mem_nhdsWithin] with w hw hwε hwS
      obtain ⟨hpS, hp0⟩ := hpne hwS
      have hp1 := hne1 _ hwε
      simp only [hg]
      rw [hfΦ _ hpS hp0 hp1 (lt_of_lt_of_le hw (neg_le_neg (le_max_right _ _)))]
      refine hR' _ ⟨(turnCoord_I_spec hpS hp0 hp1).1.1, ?_⟩
      show R' ≤ -1 * (turnCoord I (w.re, w.im)).2
      linarith [le_max_left R' c]
  obtain ⟨U, hUx, hUy, hUv, hUf⟩ := exists_continuousMap_of_ends
    (hfcont.comp hpair.continuousOn fun w hw => hpne hw) hgx hgv hgy
  have hU₁ : ∀ p ∈ S \ {0}, cornerForm 1 (diskExtension U) p = f p := fun p hp => by
    have hw := re_coord_mem hp.1
    have hv := stripMap_notMem_vertices hw fun h => hp.2
      (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
    rw [cornerForm, discChart, one_mul, diskExtension,
      dif_pos (StripDisc.stripMap_mem_closedBall hw),
      hUf ⟨stripMap (p.1 + p.2 * I), StripDisc.stripMap_mem_closedBall hw⟩ hv.1 hv.2.1 hv.2.2,
      stripInv_stripMap hw]
    simp
  have hU₂ : EqOn (cornerForm (-I) (diskExtension U)) w₂ (D₂ ∩ S) := fun p hp => by
    have hpc : p ∈ cornerDomain ∩ S := ⟨hD₂c hp.1, hp.2⟩
    rw [hcf _ hpc, hU₁ _ ⟨(turnCoord_neg_I_spec hpc).1, (turnCoord_neg_I_spec hpc).2.1⟩,
      hf₂ p hp]
  have hne0 : ∀ {p : ℝ × ℝ}, ε < dist p 0 → p ≠ 0 := fun h h0 => by
    rw [h0, dist_self] at h
    linarith
  have hU₃ : EqOn (cornerForm 1 (diskExtension U)) w₃ (D₃ ∩ S) := fun p hp =>
    (hU₁ p ⟨hp.2, hne0 hp.1.2⟩).trans (hf₃ hp)
  have hU₁' : EqOn (cornerForm 1 (diskExtension U)) w₁ (D₁ ∩ S) := fun p hp =>
    (hU₁ p ⟨hp.2, hne0 hp.1.2⟩).trans (hf₁ hp)
  have hs₁ := hw₁.congr_strip hU₁'
  have hs₂ := hw₂.congr_strip hU₂
  have hs₃ := hw₃.congr_strip hU₃
  -- the edges
  have hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v' U := by
    have hgen : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ) ∉ triangleVertices →
        (0 ≤ (z : ℂ).re → U z ∈ torus (range ∘ D.curve i)) ∧
        ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → U z ∈ torus (range ∘ D.curve j)) ∧
        ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → U z ∈ torus (range ∘ D.curve l)) := by
      intro z hn hv
      simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
      have hre0 : (z : ℂ).re ≠ 0 := fun h => by
        have h2 : (z : ℂ).im * (z : ℂ).im = 1 := by
          have := Complex.normSq_eq_norm_sq (z : ℂ)
          rw [hn, normSq_apply, h] at this
          simpa using this
        rcases mul_self_eq_one_iff.1 h2 with h' | h'
        · exact hv.2.2 (Complex.ext (by simp [h]) (by simp [h']))
        · exact hv.1 (Complex.ext (by simp [h]) (by simp [h']))
      set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
      have hw := re_stripInv_mem (z := (z : ℂ)) hn.le hv.1 hv.2.2
      have hp0 : p ≠ 0 := fun h => hv.2.1 (by
        rw [← stripMap_stripInv_of_ne hn.le hv.1 hv.2.2,
          show stripInv (z : ℂ) = 0 from Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h),
          stripMap_zero_eq])
      have hval : U z = cornerForm 1 (diskExtension U) p := by
        rw [hU₁ p ⟨hre hw, hp0⟩, hUf z hv.1 hv.2.1 hv.2.2]
        rfl
      have him : (0 < (z : ℂ).im ↔ 0 < p.2) ∧ ((z : ℂ).im < 0 ↔ p.2 < 0) := by
        rw [← stripMap_stripInv_of_ne hn.le hv.1 hv.2.2]
        exact ⟨im_stripMap_pos_iff hw, im_stripMap_neg_iff hw⟩
      rcases lt_or_gt_of_ne hre0 with hneg | hpos
      swap
      · refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hpos), fun h => absurd h (not_le.2 hpos)⟩
        have hs : p.1 = 1 := re_stripInv_eq_one hn hpos
        have hd : ε < dist p 0 := lt_of_lt_of_le hε1
          (le_trans (by simp [hs]) (le_max_left (dist p.1 0) (dist p.2 0)))
        rw [hval, show p = (1, p.2) from Prod.ext hs rfl]
        exact hs₃.edge_one p.2 ⟨Or.inl one_pos, by rw [← hs]; exact hd⟩
      refine ⟨fun h => absurd h (not_le.2 hneg), ?_⟩
      have hs : p.1 = 0 := re_stripInv_eq_zero hn hneg
      have him0 : (z : ℂ).im ≠ 0 := fun h => hv.2.1 (Complex.ext (by
        have := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [hn, normSq_apply, h] at this
        simp only [mul_zero, add_zero, one_pow] at this
        rcases mul_self_eq_one_iff.1 this with h' | h'
        · linarith
        · simp [h']) (by simp [h]))
      by_cases hd : ε < dist p 0
      · refine ⟨fun _ h => ?_, fun _ h => ?_⟩
        · have ht := him.2.1 (lt_of_le_of_ne h him0)
          rw [hval, show p = (0, p.2) from Prod.ext hs rfl]
          exact hs₁.edge_zero p.2 ⟨Or.inr ht, by rw [← hs]; exact hd⟩
        · have ht := him.1.1 (lt_of_le_of_ne h him0.symm)
          rw [hval, show p = (0, p.2) from Prod.ext hs rfl]
          exact hs₃.edge_zero p.2 ⟨Or.inr ht, by rw [← hs]; exact hd⟩
      have hd' := not_lt.1 hd
      obtain ⟨hΦS, hΦeq, -, -⟩ := turnCoord_I_spec (hre hw) hp0 (hne1 p hd')
      have hlt := hεc p (hre hw) hp0 hd'
      have hval' : U z = cornerForm (-I) (diskExtension U) (turnCoord I p) :=
        hval.trans (congrArg (diskExtension U) hΦeq.symm)
      have hwz : stripMap (stripInv (z : ℂ)) = z := stripMap_stripInv_of_ne hn.le hv.1 hv.2.2
      have hΦ1 : (turnCoord I p).1 = (stripInv (I * (z : ℂ))).re := by
        simp [turnCoord, hp, hwz]
      have hIn : ‖I * (z : ℂ)‖ = 1 := by simpa using hn
      refine ⟨fun _ h => ?_, fun _ h => ?_⟩
      · have h1 : (turnCoord I p).1 = 1 := hΦ1.trans (re_stripInv_eq_one hIn (by
          have := lt_of_le_of_ne h him0
          simpa using this))
        rw [hval', show turnCoord I p = (1, (turnCoord I p).2) from Prod.ext h1 rfl]
        exact hs₂.edge_one _ hlt
      · have h1 : (turnCoord I p).1 = 0 := hΦ1.trans (re_stripInv_eq_zero hIn (by
          have := lt_of_le_of_ne h him0.symm
          simpa using this))
        rw [hval', show turnCoord I p = (0, (turnCoord I p).2) from Prod.ext h1 rfl]
        exact hs₂.edge_zero _ hlt
    refine ⟨hUx, hUy, hUv, fun z hn h => ?_, fun z hn h h' => ?_, fun z hn h h' => ?_⟩ <;>
      by_cases hv : (z : ℂ) ∈ triangleVertices
    · rcases hv with h1 | h1 | h1
      · rw [hUx z h1]; exact hx'.2
      · simp [h1] at h; linarith
      · rw [hUv z h1]; exact hv'.2
    · exact (hgen z hn hv).1 h
    · rcases hv with h1 | h1 | h1
      · rw [hUx z h1]; exact hx'.1
      · rw [hUy z h1]; exact hy'.2
      · exact absurd h' (by simp [mem_singleton_iff.1 h1])
    · exact (hgen z hn hv).2.1 h h'
    · rcases hv with h1 | h1 | h1
      · simp [h1] at h'; linarith
      · rw [hUy z h1]; exact hy'.1
      · rw [hUv z h1]; exact hv'.1
    · exact (hgen z hn hv).2.2 h h'
  -- the equation
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J z p (J z p w) = -w := fun z hz p w =>
    (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ p w
  have hin : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension U) z ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension U) z I =
          J z (diskExtension U z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension U) z (1 : ℂ)) := by
    intro z hz
    have hn := mem_ball_zero_iff.1 hz
    have hpos := re_stripInv_pos hn
    set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
    by_cases hd : ε < dist p 0
    · exact contMDiffAt_and_equation_of_cornerForm norm_one hJ hs₃ hz (by
        rw [inv_one, one_mul]
        exact ⟨Or.inl hpos, hd⟩)
    · have hlt := hεc p (hre ⟨hpos.le, (re_stripInv_lt_one hn).le⟩)
        (fun h => hpos.ne' (congrArg Prod.fst h)) (not_lt.1 hd)
      refine contMDiffAt_and_equation_of_cornerForm (r := -I) (by simp) hJ hs₂ hz ?_
      have h2 : (turnCoord I p).2 = (stripInv (I * z)).im := by
        simp [turnCoord, hp, stripMap_stripInv hn]
      show (stripInv ((-I)⁻¹ * z)).im < -c
      rw [show ((-I : ℂ))⁻¹ = I by simp [inv_neg], ← h2]
      exact hlt
  refine ⟨φ, ⟨x', hx'.2, hx'.1⟩, ⟨y', hy'.2, hy'.1⟩, ⟨v', hv'.2, hv'.1⟩, Quot.mk _ ⟨U, hW⟩, U, q,
    B₁, B₂, B₃, lt_min hq₁ (lt_min hq₂ hq₃), hφ, ⟨hW, rfl,
      fun z hz => (hin z hz).1.contMDiffWithinAt, fun z hz => (hin z hz).2⟩,
    hP₁.congr_right (fun p hp => congrArg e (hU₁' hp)) hD₁o,
    hP₂.congr_right (fun p hp => congrArg e (hU₂ hp)) hD₂o,
    hP₃.congr_right (fun p hp => congrArg e (hU₃ hp)) hD₃o⟩

end FurtherProofs.FloerNaturality
