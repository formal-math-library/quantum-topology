import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SectionShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.IsotopicCircles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CLS.SectionTurns
import Canon.Lemmas.Topology.DiscBoundary

/-!
# The Euler measure from the turns against a section

Let a function be constant on the regions of two crossing families of smooth circles on a closed
surface and jump by `A i` across `a i` and by `B i` across `b i`, and let a section of the fourth
power of the tangent lines have finitely many zeros, off the circles, where the function is zero.
The quotient of the tangent section of the families by this one winds the sign at the zeros of
the first and turns as the circles against the second.  So four times the Euler measure is the sum
of the jumps times the turns.  A closed surface has sections with zeros in any open set, and a
circle carried by an isotopy that keeps it off the zeros keeps its turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.four_mul_eulerMeasure_eq`: the identity.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_section_zeros_subset`: sections with
  zeros in an open set.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.circleTurning_ambientIsotopy`: the turns of
  a carried circle. -/

open Set Filter Topology Metric FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [RiemannSurface S] [CompactSpace S] in
/-- A phase of the ratio of the velocity to a section along a curve rises by its turns. -/
theorem exists_phase_velocityRatio {σ : S → ℂ} {c : Circle → S}
    (hc : Continuous (velocityRatio σ c)) (h0 : ∀ t, velocityRatio σ c t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ θ, Complex.exp (L θ) = velocityRatio σ c (Circle.exp θ)) ∧
      (L (2 * π)).im - (L 0).im = 2 * π * circleTurning σ c := by
  obtain ⟨L, hL', hLe'⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).starConvex (mem_univ 0)) (mem_univ 0)
    (F := fun t : ℝ => velocityRatio σ c (Circle.exp t))
    (hc.comp Circle.exp.continuous).continuousOn fun t _ => h0 _
  have hL : Continuous L := continuousOn_univ.1 hL'
  refine ⟨L, hL, fun θ => hLe' θ (mem_univ θ), ?_⟩
  have e := loopTurns_mul_two_pi hc h0 0
  rw [zero_add, Increment.increment_eq hL.continuousOn fun t _ => hLe' t (mem_univ t)] at e
  have e' := congrArg Complex.im e
  simp [circleTurning] at e' ⊢
  linarith

open scoped Classical in
/-- **The Euler measure from the turns against a section.**  For a function that is constant on
the regions and vanishes at the zeros of the section, four times the Euler measure is the sum of
its jumps times the turns of the circles against the section. -/
theorem four_mul_eulerMeasure_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {g : S → ℤ}
    (hg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, g s = regionValue g R) {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    {Z : Finset S} (hσ0 : ∀ p ∉ Z, σ p ≠ 0) (hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b))
    (hgZ : ∀ q ∈ Z, g q = 0) {A B : Fin d → ℤ}
    (hA : ∀ i θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) → HasJump g (a i) θ (A i))
    (hB : ∀ i θ, (∀ k, b i (Circle.exp θ) ∉ range (a k)) → HasJump g (b i) θ (B i)) :
    4 * eulerMeasure (range ∘ a) (range ∘ b) g =
      ((∑ i, A i * circleTurning σ (a i) + ∑ i, B i * circleTurning σ (b i) : ℤ) : ℚ) := by
  obtain ⟨τ, Zτ, sgn, ψ, hτ, hzero, hsgn, hτa, hψ, hτb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hZτ := IND.zeros_subset_offCurves ha hb hzero hτa hτb
  set P := Z ∪ Zτ
  have hPoff : ↑P ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rw [Finset.coe_union]
    exact union_subset hZ hZτ
  have hopen : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    isOpen_offCurves ha.isClosed_range hb.isClosed_range
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ P → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ offCurves (range ∘ a) (range ∘ b)) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          ((((hO q).2.inter hopen).mem_nhds
            (by rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact ⟨(hO q).1, hPoff hq⟩)))))
      exact ⟨ρ, fun _ => ⟨hρ, hρs⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.trans inter_subset_left⟩
  have hdisc : ∀ q ∈ P, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offCurves (range ∘ a) (range ∘ b) :=
    fun q hq => image_subset_iff.2 ((hr q hq).2.trans inter_subset_right)
  have honly : ∀ q ∈ P, ∀ p ∈ P,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := by
    intro q hq p hp hpq
    by_contra hne
    exact Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  set h : S → ℂ := fun p => τ p / σ p with hh_def
  have hh : ContinuousOn h (P : Set S)ᶜ := fun p hp =>
    (continuousAt_section_div hσ hτ
      (hσ0 p fun e => hp (Finset.mem_union_left _ e))).continuousWithinAt
  have h0 : ∀ p ∉ P, h p ≠ 0 := fun p hp => div_ne_zero
    (fun e => hp (Finset.mem_union_right _ ((hzero p).1 e)))
    (hσ0 p fun e => hp (Finset.mem_union_left _ e))
  have hex : ∀ q : S, ∃ n : ℤ, q ∈ P → HasWinding
      (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) n ∧ (q ∉ Z → n = sgn q) := by
    intro q
    by_cases hq : q ∈ P
    swap
    · exact ⟨0, fun e => absurd e hq⟩
    set c := chartAt ℂ q
    obtain ⟨hr0, hb'⟩ := hball q hq
    have hm : MapsTo (fun z : ℂ => c q + r q * z) (closedBall 0 1) (closedBall (c q) (r q)) :=
      fun z hz => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hz)
    have hoff : ∀ z : ℂ, ‖z‖ = 1 → c.symm (c q + r q * z) ∉ P := fun z hz hP => by
      have hz1 : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      have := congrArg c (honly q hq _ hP ⟨_, hm hz1, rfl⟩)
      rw [c.right_inv (hb' (hm hz1)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hr0.ne')] at this
      simp [this] at hz
    obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => h (c.symm (c q + r q * z)))
      (hh.comp ((c.continuousOn_symm.mono hb').comp (by fun_prop)
        fun z hz => hm (sphere_subset_closedBall hz))
        fun z hz => hoff z (mem_sphere_zero_iff_norm.1 hz))
      fun z hz => h0 _ (hoff z hz)
    refine ⟨n, fun _ => ⟨hn, fun hqZ => ?_⟩⟩
    have hwτ := hasWinding_quarticComponent hτ hzero hsgn hr0 hb' fun p hp hpq =>
      honly q hq p (Finset.mem_union_right _ hp) hpq
    have hwσ := hasWinding_section_zero hσ hr0 hb' fun x hx => hσ0 x fun hxZ => hqZ
      (honly q hq x (Finset.mem_union_left _ hxZ) hx ▸ hxZ)
    have hqτ : q ∈ Zτ := (Finset.mem_union.1 hq).resolve_left hqZ
    rw [if_pos hqτ] at hwτ
    have he := ((hwσ.mul hn).congr fun z hz => ?_).unique hwτ
    · linarith
    · simp only [h, IND.quarticComponent]
      rw [mul_assoc, mul_div_cancel₀ _ (hσ0 _ fun e => hoff z hz (Finset.mem_union_left _ e))]
  choose n hn using hex
  have hgoff : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, g z = g p := fun p hp => by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    filter_upwards [(hopen.connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn hp)] with z hz
    rw [hg _ ⟨p, hp, rfl⟩ z hz, hg _ ⟨p, hp, rfl⟩ p (mem_connectedComponentIn hp)]
  have hjump : ∀ k θ, (∀ k', k' ≠ k → Sum.elim a b k (Circle.exp θ) ∉ range (Sum.elim a b k')) →
      HasJump g (Sum.elim a b k) θ (Sum.elim A B k) := by
    rintro (k | k) θ hk
    exacts [hA k θ fun i => hk (Sum.inr i) Sum.inr_ne_inl,
      hB k θ fun i => hk (Sum.inl i) Sum.inl_ne_inr]
  have hoffcurves : ∀ p, p ∉ ⋃ k, range (Sum.elim a b k) →
      p ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro p hp (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hp (mem_iUnion.2 ⟨Sum.inl k, hk⟩), hp (mem_iUnion.2 ⟨Sum.inr k, hk⟩)]
  have hσc : ∀ k t, σ (Sum.elim a b k t) ≠ 0 := by
    intro k t
    refine hσ0 _ fun e => hZ e ?_
    rcases k with k | k
    exacts [Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩), Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)]
  have hN : ∀ k, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      h (Sum.elim a b k (Circle.exp θ)) / ‖h (Sum.elim a b k (Circle.exp θ))‖) ∧
      ϑ (2 * π) - ϑ 0 = 2 * π * (circleTurning σ (Sum.elim a b k) : ℤ) := by
    have key : ∀ {c : Circle → S}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => c (Circle.exp θ)) →
        (∀ t, velocity c t ≠ 0) → (∀ t, σ (c t) ≠ 0) → ∀ χ : Circle → ℝ, Continuous χ →
        (∀ t, ∃ ρ : ℝ, 0 < ρ ∧ τ (c t) = ρ * velocity c t ^ 4 * Complex.exp (χ t * Complex.I)) →
        ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
          h (c (Circle.exp θ)) / ‖h (c (Circle.exp θ))‖) ∧
          ϑ (2 * π) - ϑ 0 = 2 * π * (circleTurning σ c : ℤ) := by
      intro c hc hv hσc χ hχ hτc
      obtain ⟨L, hL, hLe, hLn⟩ := exists_phase_velocityRatio
        (continuous_velocityRatio hσ hc hσc) (velocityRatio_ne_zero hv hσc)
      refine ⟨fun θ => (L θ).im + χ (Circle.exp θ), by fun_prop, fun θ => ?_, ?_⟩
      · obtain ⟨ρ, hρ, e⟩ := hτc (Circle.exp θ)
        have hval : h (c (Circle.exp θ)) = Complex.exp (Real.log ρ + L θ +
            χ (Circle.exp θ) * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_add, hLe, ← Complex.ofReal_exp, Real.exp_log hρ,
            velocityRatio, hh_def]
          simp only [e]
          ring
        rw [hval, Complex.exp_div_norm_exp]
        congr 3
        simp
      · simp only [Circle.exp_two_pi, Circle.exp_zero]
        linarith
    rintro (k | k)
    · exact key ((hsa k).of_le (by simp)) (ha.velocity_ne_zero k) (hσc (Sum.inl k)) (fun _ => 0)
        continuous_const fun t => by simpa using hτa k t
    · exact key ((hsb k).of_le (by simp)) (hb.velocity_ne_zero k) (hσc (Sum.inr k))
        (fun t => ψ (b k t)) (hψ.comp (hb.continuous k)) (hτb k)
  have hdc : ∀ q ∈ P, ∀ k, Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
      (range (Sum.elim a b k)) := by
    refine fun q hq k => Set.disjoint_left.2 fun p hp hk => (hdisc q hq hp).2 ?_
    rcases k with k | k
    exacts [Or.inl (mem_iUnion.2 ⟨k, hk⟩), Or.inr (mem_iUnion.2 ⟨k, hk⟩)]
  have hmain := sum_winding_mul_eq_sum_turn (isArrangement_sum_elim ha hb hab)
    (fun p hp => hgoff p (hoffcurves p hp)) hjump hh h0 hball
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun z hz => (hdisc p hp hz).1)
      fun z hz => (hdisc q hq hz).1) hdc (fun q hq => (hn q hq).1) hN
  have hleft : ∑ q ∈ P, n q * g q = ∑ q ∈ Zτ, sgn q * g q := by
    rw [← Finset.sum_subset Finset.subset_union_right fun q hq hqτ => by
      rw [hgZ q ((Finset.mem_union.1 hq).resolve_right hqτ), mul_zero]]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hqZ : q ∈ Z
    · rw [hgZ q hqZ, mul_zero, mul_zero]
    · rw [(hn q (Finset.mem_union_right _ hq)).2 hqZ]
  rw [hleft, Fintype.sum_sum_type] at hmain
  simp only [Sum.elim_inl, Sum.elim_inr] at hmain
  rw [← hmain]
  exact (IND.sum_mul_eq_four_mul_eulerMeasure hg hZτ hsum).symm

omit [CompactSpace S] [RiemannSurface S] in
/-- An open set with a point has infinitely many. -/
theorem infinite_of_isOpen {U : Set S} (hU : IsOpen U) {z : S} (hz : z ∈ U) : U.Infinite := by
  set c := chartAt ℂ z
  have h : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c z) := inter_mem
    (c.open_target.mem_nhds (mem_chart_target ℂ z))
    ((c.continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds
      (by rw [c.left_inv (mem_chart_source ℂ z)]; exact hU.mem_nhds hz))
  exact ((infinite_of_mem_nhds (c z) h).image
    (c.symm.injOn.mono inter_subset_left)).mono (image_subset_iff.2 inter_subset_right)

/-- **A section with zeros in an open set.**  A connected closed surface has a section with
finitely many zeros, all in any given open set that is not empty. -/
theorem exists_section_zeros_subset [ConnectedSpace S] {U : Set S} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ (σ : S → ℂ) (Z : Finset S), (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source) ∧ (∀ p ∉ Z, σ p ≠ 0) ∧ ↑Z ⊆ U := by
  classical
  obtain ⟨σ₀, Z, -, hσ₀, hZ, -, -, -⟩ :=
    IND.exists_quarticSection_off (S := S) (C := ∅) (by simp)
  have hinf := infinite_of_isOpen hU hne.some_mem
  set y : Z → S := fun q => hinf.natEmbedding _ (Fintype.equivFin Z q).val
  have hy : Function.Injective y := fun p q h => (Fintype.equivFin Z).injective
    (Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h)))
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨φ, hφy, -, hφi⟩ := Manifold.exists_diffeomorph_forall_apply_eq
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex])
    (fun x => BoundarylessManifold.isInteriorPoint) Subtype.val_injective hy
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det := fun p => by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hφi.exists_family
    have h := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Ψ hΨ h0 1 p (mem_univ p)
    rwa [show (⇑(Ψ 1) : S → S) = φ from funext h1] at h
  refine ⟨moveSection φ σ₀, Z.image φ,
    fun χ hχ => continuousOn_quarticComponent_moveSection φ hσ₀ hχ, fun p hp h => hp ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := φ.surjective p
    exact Finset.mem_image_of_mem _ ((hZ q).1 ((moveSection_eq_zero_iff φ hdet q).1 h))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [hφy ⟨q, hq⟩]
    exact (hinf.natEmbedding _ (Fintype.equivFin Z ⟨q, hq⟩).val).2

omit [CompactSpace S] in
/-- **A carried circle keeps its turns** against a section without zeros on its track. -/
theorem circleTurning_ambientIsotopy {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    {K : Set S} (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hv : ∀ t, velocity c t ≠ 0)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, σ (A.map s (c t)) ≠ 0) :
    circleTurning σ c = circleTurning σ (A.map 1 ∘ c) := by
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, velocity (fun t => A.map s (c t)) t ≠ 0 := fun s _ t => by
    rw [show (fun t => A.map s (c t)) = A.map s ∘ c from rfl,
      MOV.velocity_comp hc (A.map s).contMDiff]
    exact fun e => hv t (MOV.injective_mfderiv (A.map s) _ (e.trans (map_zero _).symm))
  have h := circleTurning_eq_of_regular hσ (G := fun p : ℝ × Circle => A.map p.1 (c p.2))
    ((A.contMDiff_map.comp (contMDiff_fst.prodMk (hc.comp contMDiff_snd))).of_le (by simp))
    hvel h0
  simp only [A.map_zero] at h
  exact h

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
