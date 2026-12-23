/-
Local coordinates for solutions of the equation of anti-self-duality with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SolutionFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily

/-!
# The conditions in local coordinates

Near a solution `z` of a path of equations, at which the linearised equation is onto, the conditions
of insertions are a differentiable function of a time, a twisted form of class `L²_1` and the
coordinates of the points.  At the zeros of the equation it has the values of the conditions.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_valueMap`: the function and its derivative.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function of a time, of the parameter of a zero and of points, as a function of the zero. -/
private theorem exists_hasFDerivAt_comp {Λ J K X Y : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K]
    [NormedSpace ℝ K] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {n : ℕ} (hn : n ≠ 0) {κ : Λ × J → K} (hκ : ContDiffAt ℝ n κ 0) (hκ0 : κ 0 = 0)
    {V : (Λ × K) × X → Y} {t : Λ} (hV : ContDiffAt ℝ n V ((t, 0), 0)) {D : (Λ × K) × X →L[ℝ] Y}
    (hD : HasFDerivAt V D ((t, 0), 0)) :
    ContDiffAt ℝ n (fun u : (Λ × J) × X => V ((t + u.1.1, κ u.1), u.2)) 0 ∧
      ∃ D' : (Λ × J) × X →L[ℝ] Y,
        HasFDerivAt (fun u : (Λ × J) × X => V ((t + u.1.1, κ u.1), u.2)) D' 0 ∧
        ∀ v ξ, D' (v, ξ) = D ((v.1, fderiv ℝ κ 0 v), ξ) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set η := fun u : (Λ × J) × X => ((t + u.1.1, κ u.1), u.2) with hη
  have hη0 : η 0 = ((t, 0), 0) := by simp [hη, hκ0]
  have hκ' : ContDiffAt ℝ n (fun u : (Λ × J) × X => κ u.1) 0 :=
    ContDiffAt.comp (0 : (Λ × J) × X) (f := Prod.fst) hκ contDiffAt_fst
  have hηc : ContDiffAt ℝ n η 0 :=
    ((contDiffAt_const.add contDiffAt_fst.fst).prodMk hκ').prodMk contDiffAt_snd
  have hκd : HasFDerivAt (fun u : (Λ × J) × X => κ u.1) (fderiv ℝ κ 0 ∘L .fst ℝ _ _) 0 :=
    HasFDerivAt.comp (0 : (Λ × J) × X) (f := Prod.fst) (hκ.differentiableAt hn').hasFDerivAt
      hasFDerivAt_fst
  have hηd : HasFDerivAt η (((ContinuousLinearMap.fst ℝ Λ _ ∘L .fst ℝ _ _).prod
      (fderiv ℝ κ 0 ∘L .fst ℝ _ _)).prod (.snd ℝ _ _)) 0 :=
    ((hasFDerivAt_fst.fst.const_add t).prodMk hκd).prodMk hasFDerivAt_snd
  rw [← hη0] at hV hD
  exact ⟨hV.comp 0 hηc, _, hD.comp 0 hηd, fun v ξ => rfl⟩

private theorem fderiv_comp_fst {Z K V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Z → V}
    {z : Z} (hf : DifferentiableAt ℝ f z) (k : K) (v : Z) (l : K) :
    fderiv ℝ (fun p : Z × K => f p.1) (z, k) (v, l) = fderiv ℝ f z v :=
  DFunLike.congr_fun (HasFDerivAt.comp (z, k) (f := Prod.fst) hf.hasFDerivAt
    hasFDerivAt_fst).fderiv (v, l)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {C : Insertions e G ι κ' Φ} {n : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ}

/-- The conditions for insertions and connections with independent parameters. -/
private theorem exists_hasFDerivAt_prod (hC : C.IsFamily n F W φ) {x : ι → M}
    (hx : ∀ i, x i ∈ C.region i) {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {A : K → Fin 4 → M → ℍ[ℝ]} (hc : ∀ k j, Continuous (A k j)) (hre : ∀ k j y, (A k j y).re = 0)
    (t : Λ) (k : K) (hA : ∀ i, ∀ y ∈ C.region i, ∀ j,
      ContMDiffAt (𝓘(ℝ, K).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun u => A u.1 j u.2) (k, y)) (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun p : (Λ × K) × (ι → ℍ[ℝ]) => (C.vary (W p.1.1) (φ p.1.1)).value q (A p.1.2)
      fun i => frameShift e (x i) (p.2 i)) ((t, k), 0) ∧
    ∃ D : (Λ × K) × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ,
      HasFDerivAt (fun p : (Λ × K) × (ι → ℍ[ℝ]) => (C.vary (W p.1.1) (φ p.1.1)).value q (A p.1.2)
        fun i => frameShift e (x i) (p.2 i)) D ((t, k), 0) ∧
      ∀ v l ξ (a : Fin 4 → M → ℍ[ℝ]), (∀ i, ∀ y ∈ C.region i, ∀ j,
          fderiv ℝ (fun k => A k j y) k l = a j y) →
        D ((v, l), ξ) = (C.vary (W t) (φ t)).derivForm q (A k) a x +
          (C.vary (fun i k y => fderiv ℝ (fun t => W t i k y) t v)
            fun i y => fderiv ℝ (fun t => φ t i y) t v).value q (A k) x +
          (C.vary (W t) (φ t)).derivPoints q (A k) x ξ := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hC' := hC.comp (Z' := Λ × K) contDiff_fst
  have hA' : ∀ i, ∀ y ∈ C.region i, ∀ j, ContMDiffAt (𝓘(ℝ, Λ × K).prod I) 𝓘(ℝ, ℍ[ℝ]) n
      (fun u : (Λ × K) × M => A u.1.2 j u.2) ((t, k), y) := fun i y hy j =>
    ContMDiffAt.comp ((t, k), y) (hA i y hy j)
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have h1 := hC'.contDiffAt_value (q := q) hx (fun p => hc p.2) (fun p => hre p.2) hA'
  obtain ⟨D, hD, hD'⟩ := hC'.exists_hasFDerivAt_value (q := q) hx (fun p => hc p.2)
    (fun p => hre p.2) hA' hn
  refine ⟨h1, D, hD, fun v l ξ a ha => (hD' (v, l) ξ).trans ?_⟩
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (funext fun i => Prod.ext ?_ ?_)) rfl
  · refine hC.derivForm_congr t hx _ fun i j y hy => ?_
    rw [← ha i y hy j]
    exact DFunLike.congr_fun (HasFDerivAt.comp (t, k) (f := Prod.snd) ((ContMDiffAt.comp k
      (hA i y hy j) (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
        hn').hasFDerivAt hasFDerivAt_snd).fderiv (v, l)
  · exact Finset.sum_congr rfl fun m _ => congrArg (· • _)
      (fderiv_comp_fst ((hC.isWeightFamily i).differentiableAt hn t m _) k v l)
  · exact fderiv_comp_fst (((hC.contMDiff_place i).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable hn' t) k v l

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {he : IsLocalFrameOn I E ∞ e univ} [Fintype G]
  {A₀ : Fin 4 → M → ℍ[ℝ]} {κ : Type*} [Fintype κ] [CompleteSpace Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c) (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (z : SolutionSpace he P A₀) {C₁ : ℝ≥0}
  [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The conditions in local coordinates** near a solution at which the linearised equation is
onto, for insertions which depend on the time. -/
theorem SolutionSpace.exists_valueMap (hn : n ≠ 0)
    (hE : ContDiffAt ℝ n (z.equation hP hN hA₀ ht.out hC₁ hd) 0)
    (hsurj : Function.Surjective (z.linearisation hP hN hA₀ ht.out hC₁ hd))
    [FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC₁ hd).ker]
    (hs : ∀ᶠ x in 𝓝 0, z.equation hP hN hA₀ ht.out hC₁ hd x = 0 → ∃ y, z.IsTranslate x y)
    (hC : C.IsFamily n F W φ) (hCP : ∀ i, ∀ᶠ t in 𝓝 z.time, Disjoint (C.region i) (P t).support)
    {x : ι → M} (hx : ∀ i, x i ∈ C.region i) :
    ∃ (V : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) → ι → ℍ[ℝ] × Φ)
      (D : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ),
      ContDiffAt ℝ n V 0 ∧ HasFDerivAt V D 0 ∧
      (∀ᶠ u in 𝓝 0, z.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 → ∀ y, z.IsTranslate u.1 y →
        V u = (C.vary (W y.time) (φ y.time)).value q y.form fun i => frameShift e (x i) (u.2 i)) ∧
      ∀ v w ξ, z.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 →
        (∀ i, HasValueOn v.2 (C.region i) w) →
        D (v, ξ) = (C.vary (W z.time) (φ z.time)).derivForm q z.form (components w) x +
          (C.vary (fun i k y => fderiv ℝ (fun t => W t i k y) z.time v.1)
            fun i y => fderiv ℝ (fun t => φ t i y) z.time v.1).value q z.form x +
          (C.vary (W z.time) (φ z.time)).derivPoints q z.form x ξ := by
  obtain ⟨f, Y, κ₀, ⟨hf, hf0, hY0, hfY⟩, hκ, hκ0, hκY, hfd⟩ :=
    z.exists_family hP hN hA₀ hC₁ hd hn hE hsurj hs
  have htime : Tendsto (fun k => (Y k).time) (𝓝 0) (𝓝 z.time) := by
    have h1 : ContinuousAt (fun k => z.time + (f k).1) 0 :=
      continuousAt_const.add (continuous_fst.continuousAt.comp hf.continuousAt)
    rw [ContinuousAt, hf0, Prod.fst_zero, add_zero] at h1
    exact h1.congr' (hfY.mono fun k hk => hk.2.time_eq.symm)
  have hPY := fun i => htime.eventually (hCP i)
  obtain ⟨h1, D, hD, hD'⟩ := exists_hasFDerivAt_prod (q := q) hC hx (A := fun k => (Y k).form)
    (fun k j => ((Y k).isSolution.isConnection j).1.continuous)
    (fun k j => ((Y k).isSolution.isConnection j).2.1) z.time 0 (fun i y hy j =>
      z.contMDiffAt_form hP hN hA₀ hC₁ hd hf hfY (hC.isOpen_region i) (hPY i) hy j) hn
  obtain ⟨hV, D', hV', hDD'⟩ := exists_hasFDerivAt_comp hn hκ hκ0 h1 hD
  refine ⟨_, D', hV, hV', ?_, fun v w ξ hv hw => ?_⟩
  · filter_upwards [(continuous_fst.tendsto (0 : (Λ × TwistedJets (twistForm q)
      imaginaryForms he) × (ι → ℍ[ℝ]))).eventually hκY] with u hu h0 y hy
    rw [← (hu h0).eq hy, (hu h0).time_eq]
  · rw [hDD', hD' v.1 _ ξ (components w) fun i y hy j => ?_, hY0]
    refine z.fderiv_form_eq hP hN hA₀ hC₁ hd hf hfY (hC.isOpen_region i) (hPY i) hy hn ?_ j
    rw [hfd v hv]
    exact hw i

end FurtherProofs.PropertyP
