/-
Chains of limits of solutions for converging paths of structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceCompact
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusFamily

/-!
# Chains for converging paths

Let paths of almost complex structures tend to a path of analytic data.  Solutions of these paths on
the strip without boundedly many squares whose sides tend to zero, with bounded Dirichlet integral
there and ends at two generators, have a subsequence that converges in windows of time to a chain of
solutions of the limit path, and maps to the circle turn as along that chain.

## Main results

* `FurtherProofs.FloerNaturality.isStripSolution_of_isPuncturedLimit`: the limits in the windows
  solve the equation of the limit path.
* `FurtherProofs.FloerNaturality.exists_turning_chain_of_tendsto`: the chain.
-/

open Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}

/-- **Punctured limits solve the limit equation.**  A smooth map of the strip that is, off finitely
many points, the limit of solutions of converging paths solves the equation of the limit path. -/
theorem isStripSolution_of_isPuncturedLimit (T : IsStripTarget (E := E) T₀ T₁ e)
    {K : ℕ → EndomorphismPath 𝓘(ℝ, E) X} (hK : ∀ n, IsAlmostComplexPath 𝓘(ℝ, E) (K n))
    {J : EndomorphismPath 𝓘(ℝ, E) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (ht : Tendsto K atTop (𝓝 J)) {O : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => K n z.1) (O n) (v n)) {B : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {w : ℝ × ℝ → X}
    (hw : IsStripSolution T₀ T₁ F univ w)
    (hlim : IsPuncturedLimit (fun n z => e (v n z)) 0 B (e ∘ w))
    (hO : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B, ∀ᶠ n in atTop, z ∈ O n) :
    IsStripSolution T₀ T₁ (fun z => J z.1) univ w := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hint : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), S ∈ 𝓝 z := fun z hz =>
    prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) univ_mem
  have hsm : ContDiffOn ℝ ∞ (e ∘ w) S :=
    (T.contMDiff.comp_contMDiffOn (hw.contMDiffOn.mono fun z hz => ⟨mem_univ z, hz⟩)).contDiffOn
  obtain ⟨w', hw', hww⟩ := T.exists_isStripSolution_of_tendsto (J := fun n z => K n z.1)
    (J' := fun z => J z.1) (fun x z hz y hy => tendsto_chartCoeff_of_tendsto hK hJ ht x hz hy) hv
    (D := Bᶜ) hlim.finite.isClosed.isOpen_compl (fun z hz => hO z ⟨hz.2, hz.1⟩)
    (g := e ∘ w) (hsm.mono inter_subset_right) (fun z hz => hlim.tendsto.tendsto_at ⟨hz.2, hz.1⟩)
    (fun z hz => by
      have h := hlim.tendsto_fderiv.tendsto_at (a := z) ⟨⟨Ioo_subset_Icc_self hz.2.1, hz.2.2⟩, hz.1⟩
      refine (h.congr fun n => ?_).trans_eq ?_
      · exact fderivWithin_of_mem_nhds (hint z hz.2)
      · exact congrArg 𝓝 (fderivWithin_of_mem_nhds (hint z hz.2)))
  have heq : ∀ z ∈ Bᶜ ∩ S, w' z = w z := fun z hz => T.isClosedEmbedding.injective (hww z hz).1
  -- the equation off the punctures
  have hoff : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ B →
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z (1, 0) +
        J z.1 (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z (0, 1)) = 0 := fun z hz hzB => by
    have hev : w' =ᶠ[𝓝 z] w := by
      filter_upwards [hlim.finite.isClosed.isOpen_compl.mem_nhds hzB, hint z hz] with p h1 h2
      exact heq p ⟨h1, h2⟩
    have h := hw'.equation z ⟨hzB, hz⟩
    rwa [hev.mfderiv_eq, hev.eq_of_nhds] at h
  refine ⟨isOpen_univ, hw.contMDiffOn, fun z hz => ?_, hw.edge_zero, hw.edge_one⟩
  -- at the punctures by continuity
  set φ := chartAt E (w z) with hφ
  have hφa : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas (w z)
  have hwd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w p :=
    fun p hp => hw.contMDiffOn.contMDiffAt (by rw [univ_inter]; exact hint p hp)
  have hz1 : w z ∈ φ.source := mem_chart_source E (w z)
  have hnear : ∀ᶠ p in 𝓝 z, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ w p ∈ φ.source :=
    Filter.Eventually.and ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
      ((hwd z hz.2).continuousAt.eventually (φ.open_source.mem_nhds hz1))
  have hφw : ContDiffAt ℝ ∞ (φ ∘ w) z :=
    (((contMDiffOn_of_mem_maximalAtlas hφa).contMDiffAt (φ.open_source.mem_nhds hz1)).comp z
      (hwd z hz.2)).contDiffAt
  have hd : ContinuousAt (fderiv ℝ (φ ∘ w)) z := hφw.continuousAt_fderiv (by simp)
  have hc : ContinuousAt (fun p => chartCoeff φ (fun q => J q.1) (p, φ (w p))) z := by
    refine (continuousOn_chartCoeff_pathFamily (P := fun _ : Unit => J) continuous_const
      (fun _ => hJ) hφa 0 ((), (z.1, φ (w z))) ⟨mem_univ _, Ioo_subset_Icc_self hz.2.1,
        φ.map_source hz1⟩).tendsto.comp (f := fun p : ℝ × ℝ => ((), (p.1, φ (w p))))
          (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_const_nhds.prodMk_nhds (continuousAt_fst.prodMk hφw.continuousAt)
    · filter_upwards [hnear] with p hp
      exact ⟨mem_univ _, Ioo_subset_Icc_self hp.1.1, φ.map_source hp.2⟩
  refine equation_of_fderiv_comp_equation (J := fun q => J q.1) hφa
    ((hwd z hz.2).mdifferentiableAt (by simp)) hz1 ?_
  refine tendsto_nhds_unique (l := 𝓝[≠] z) (((hd.clm_apply continuousAt_const).add
    (hc.clm_apply (hd.clm_apply continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds) ?_
  refine tendsto_const_nhds.congr' ?_
  have hB : ∀ᶠ p in 𝓝[≠] z, p ∉ B := by
    have h := (hlim.finite.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
      (x := z) (by simp)
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with p h1 h2 h3
    exact h1 ⟨h3, h2⟩
  filter_upwards [nhdsWithin_le_nhds hnear, hB] with p hp hpB
  exact (fderiv_comp_equation hφa ((hwd p hp.1).mdifferentiableAt (by simp)) hp.2
    (J := fun q => J q.1) (hoff p hp.1 hpB)).symm

/-- The limits of solutions without squares are defined on the whole strip. -/
theorem eventually_mem_translate {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ}
    {O : ℕ → Set (ℝ × ℝ)}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n) {c : ℕ → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ∀ i,
      Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n) (δ n))) :
    ∀ᶠ n in atTop, z ∈ (fun p : ℝ × ℝ => p + ((0 : ℝ), c n)) ⁻¹' O n := by
  filter_upwards [h] with n hn
  refine hO n ⟨⟨by simpa using hz.1, mem_univ _⟩, fun h' => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h'
  refine disjoint_left.1 (hn i) (mem_closedBall_self hr.le) (ball_subset_closedBall ?_)
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hi ⊢
  simpa [sub_sub_eq_add_sub] using hi

variable {D : PointedDiagram} {A : AnalyticData D}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Chains for converging paths.**  The solutions `v n` of the paths `K n → J₀` live on open sets
containing the strip without the open squares about `Z n i` of half side `δ n → 0`, with Dirichlet
integral at most `C` outside the closed squares and ends at the generators `x` and `y`; the maps
`f n` come uniformly close to them, and the maps `G n i` of the disc to the circle are `h i (f n z)`
outside the closed squares and at the ends.  A subsequence has windows in which it converges off
finitely many points to discs of `J₀` that are not constant, from `p j` to `p (j + 1)`, and `G n i`
eventually turns as `h i` along this chain. -/
theorem exists_turning_chain_of_tendsto (hJ₀ : A.IsPath J₀)
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K n)) (ht : Tendsto K atTop (𝓝 J₀)) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {O : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n)
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => K n z.1) (O n) (v n)) {C : ℝ}
    (hC : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal C) {x y : D.Generator}
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x.1) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y.1) < ε)
    {f : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (v n z)) < ε)
    {I : Type*} [Finite I] (h : I → C(SymmetricProductSpace D.Surface D.d, Circle))
    {G : ℕ → I → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ j, δ n < dist z (Z n j)) →
      stripForm (G n i) z = h i (f n z))
    (hGe : ∀ n i, G n i StripPath.bottomPoint = h i x.1 ∧ G n i StripPath.topPoint = h i y.1) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (p : Fin (m + 1) → D.Generator)
      (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p j.castSucc).1 (p j.succ).1 (u j)),
      StrictMono ψ ∧ (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1 (Quot.mk _ ⟨u j, hu j⟩) ∧
        (∃ z z', u j z ≠ u j z') ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B j) (e ∘ stripForm (u j)) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n)))) ∧
      ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
        (Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ)),
        (∀ z, Circle.exp (Θ z) = G (ψ n) i z) → (∀ j z, Circle.exp (Θ' j z) = h i (u j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨M, hfam⟩ :=
    Persistence.exists_isStructureFamily_onePoint A.toNearlySymmetricData hJ₀ hK ht T
  have hM := tendsto_add_atTop_nat M
  have hP : Continuous fun i : OnePoint ℕ => i.elim J₀ fun n => K (n + M) :=
    (OnePoint.continuous_iff_from_nat _).2 (ht.comp hM)
  obtain ⟨ψ, m, c, B, w, p, hψ, hgap, hwin, hp, hp0, hp1, hends, hturn⟩ :=
    exists_turning_chain_of_near T hfam (fun i a => ⟨i, funext fun z => by simp [pathFamily]⟩)
      (exists_subseq_tendsto_chartCoeff hP fun i => by
        cases i with
        | infty => exact hJ₀.1
        | coe n => exact hK _)
      (Z := fun n => Z (n + M)) (hδ.comp hM) (r := fun n => (n : OnePoint ℕ))
      (fun n => hO (n + M)) (fun n => hv (n + M)) (fun n => hC (n + M)) ⟨x.2.2, x.2.1⟩
      ⟨y.2.2, y.2.1⟩ (fun n => hbot (n + M)) (fun n => htop (n + M)) (f := fun n => f (n + M))
      (fun ε hε => hM.eventually (hf ε hε)) h (G := fun n => G (n + M)) (fun n => hG (n + M))
      fun n => hGe (n + M)
  have hψM : Tendsto (fun n => ψ n + M) atTop atTop := hM.comp hψ.tendsto_atTop
  -- the limits solve the equation of the limit path
  have hw : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J₀ z.1) univ (w j) := fun j => by
    obtain ⟨⟨i, hi⟩, hlim, havoid⟩ := hwin j
    refine isStripSolution_of_isPuncturedLimit T (K := fun n => K (ψ n + M)) (fun n => hK _) hJ₀.1
      (ht.comp hψM) (O := fun n => (fun p : ℝ × ℝ => p + ((0 : ℝ), c n j)) ⁻¹' O (ψ n + M))
      (v := fun n z => v (ψ n + M) (z.1, z.2 + c n j)) (fun n => ?_) hi hlim fun z hz => ?_
    · have h1 := (hv (ψ n + M)).translate_preimage (c n j)
      have hfun : (fun z => v (ψ n + M) (z + ((0 : ℝ), c n j))) =
          fun z => v (ψ n + M) (z.1, z.2 + c n j) :=
        funext fun z => congrArg _ (Prod.ext (by simp) rfl)
      rw [hfun] at h1
      simpa using h1
    · obtain ⟨r, hr, hev⟩ := havoid z hz
      exact eventually_mem_translate (fun n => hO (ψ n + M)) hz.1 hr hev
  choose u hW hu hne hug using fun j => exists_mem_moduliSpace_of_strip hJ₀
    T.isClosedEmbedding.isEmbedding.isInducing (hw j)
    (a := ⟨p j.castSucc, (hp j.castSucc).2, (hp j.castSucc).1⟩)
    (b := ⟨p j.succ, (hp j.succ).2, (hp j.succ).1⟩) (hends j).1 (hends j).2.1 (hends j).2.2
  refine ⟨fun n => ψ n + M, m, c, B, fun j => ⟨p j, (hp j).2, (hp j).1⟩, u, hW,
    fun a b hab => Nat.add_lt_add_right (hψ hab) M, hgap, Subtype.ext hp0, Subtype.ext hp1,
    fun j => ⟨hu j, hne j, (hwin j).2.1.congr_off fun z hz => congrArg e (hug j z hz.1).symm,
      (hwin j).2.2⟩, hturn u hug fun j => ⟨(hW j).1 _ rfl, (hW j).2.1 _ rfl⟩⟩

end FurtherProofs.FloerNaturality

end
