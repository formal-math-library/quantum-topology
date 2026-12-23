/-
Charts of the space of solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.ZeroChart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FrameCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderLimit

/-!
# Charts of the space of solutions with insertions

Near a solution with insertions the classes of solutions with insertions are given by the common
zeros of the equation and of the conditions.

## Main definitions

* `FurtherProofs.PropertyP.insertionValue ι he q`: the form of a twisted jet, with coordinates of
  tangent vectors.
* `FurtherProofs.PropertyP.InsertionSpace.difference`: differences of solutions with insertions.

## Main result

* `FurtherProofs.PropertyP.InsertionSpace.exists_isZeroChart`: the chart.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Pair

variable {X K ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup K]
  [NormedSpace ℝ K] [Fintype ι]

/-- Two operators as one with values in a product with the norm of `L²`. -/
def prodMapL2 (m : X →L[ℝ] K) (T : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ]) :
    X × (ι → ℍ[ℝ]) →L[ℝ] WithLp 2 (K × PiLp 2 fun _ : ι => ℍ[ℝ]) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L m.prodMap
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℍ[ℝ]).symm.toContinuousLinearMap ∘L T)

private theorem tendsto_prodMapL2 {α : Type*} {𝓕 : Filter α} {m : α → X →L[ℝ] K} {m₀ : X →L[ℝ] K}
    (hm : Tendsto m 𝓕 (𝓝 m₀)) {T : α → ι → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hT : ∀ i, Tendsto (fun a => T a i) 𝓕 (𝓝 (.id ℝ ℍ[ℝ]))) :
    Tendsto (fun a => prodMapL2 (m a) (.pi fun i => T a i ∘L .proj i)) 𝓕
      (𝓝 (prodMapL2 m₀ (.id ℝ (ι → ℍ[ℝ])))) := by
  have h1 : Continuous fun p : (X →L[ℝ] K) × ((ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ]) => prodMapL2 p.1 p.2 :=
    continuous_const.clm_comp (continuous_fst.prod_mapL ℝ
      (continuous_const.clm_comp continuous_snd))
  have h2 : Tendsto (fun a => ContinuousLinearMap.pi fun i => T a i ∘L .proj i) 𝓕
      (𝓝 (.id ℝ (ι → ℍ[ℝ]))) := tendsto_of_forall_apply fun v => tendsto_pi_nhds.2 fun i =>
    ((ContinuousLinearMap.apply ℝ ℍ[ℝ] (v i)).continuous.tendsto _).comp (hT i)
  have h3 := (h1.tendsto (m₀, .id ℝ (ι → ℍ[ℝ]))).comp (hm.prodMk_nhds h2)
  exact h3

private theorem hasFDerivWithinAt_pair {f : ℝ × X → ℝ × K} {m : X →L[ℝ] K} {S : Set (ℝ × X)}
    {S' : Set (ℝ × X × (ι → ℍ[ℝ]))} (hS : ∀ u ∈ S', (u.1, u.2.1) ∈ S)
    {u : ℝ × X × (ι → ℍ[ℝ])}
    (hf : HasFDerivWithinAt f ((ContinuousLinearMap.id ℝ ℝ).prodMap m) S (u.1, u.2.1))
    {g : ι → ℍ[ℝ] → ℍ[ℝ]} {T : ι → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hg : ∀ i, HasFDerivAt (g i) (T i) (u.2.2 i)) :
    HasFDerivWithinAt (fun v : ℝ × X × (ι → ℍ[ℝ]) => ((f (v.1, v.2.1)).1, WithLp.toLp 2
        ((f (v.1, v.2.1)).2, WithLp.toLp 2 fun i => g i (v.2.2 i))))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (prodMapL2 m (.pi fun i => T i ∘L .proj i))) S' u := by
  have h1 : HasFDerivWithinAt (fun v : ℝ × X × (ι → ℍ[ℝ]) => f (v.1, v.2.1))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap m ∘L (ContinuousLinearMap.fst ℝ ℝ _).prod
        (.fst ℝ X (ι → ℍ[ℝ]) ∘L .snd ℝ ℝ _)) S' u :=
    hf.comp u ((ContinuousLinearMap.fst ℝ ℝ _).prod
      (.fst ℝ X (ι → ℍ[ℝ]) ∘L .snd ℝ ℝ _)).hasFDerivWithinAt hS
  have h2 : HasFDerivAt (fun (v : ℝ × X × (ι → ℍ[ℝ])) i => g i (v.2.2 i))
      (.pi fun i => T i ∘L .proj i ∘L .snd ℝ X (ι → ℍ[ℝ]) ∘L .snd ℝ ℝ _) u :=
    hasFDerivAt_pi.2 fun i => (hg i).comp u (ContinuousLinearMap.proj i ∘L
      .snd ℝ X (ι → ℍ[ℝ]) ∘L .snd ℝ ℝ (X × (ι → ℍ[ℝ]))).hasFDerivAt
  have h3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℍ[ℝ]).symm.hasFDerivAt.comp u h2
  exact h1.fst.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ K
    (PiLp 2 fun _ : ι => ℍ[ℝ])).symm.hasFDerivAt.comp_hasFDerivWithinAt u
      (h1.snd.prodMk h3.hasFDerivWithinAt))

end Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

variable (ι : Type*) [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) in
/-- The form of a twisted jet, together with the coordinates of tangent vectors at points. -/
def insertionValue : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →L[ℝ]
    WithLp 2 (Lp FormSpace 2 (frameVolume e) × PiLp 2 fun _ : ι => ℍ[ℝ]) :=
  prodMapL2 (formValue q he) (.id ℝ (ι → ℍ[ℝ]))

variable {q : G → ℍ[ℝ]} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {n : ℕ} {F : ι → κ' → Set M}
  {he : IsLocalFrameOn I E ∞ e univ} {A₀ : Fin 4 → M → ℍ[ℝ]}

omit [Fintype ι] in
theorem insertionValue_apply (x : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) :
    insertionValue ι he q x = WithLp.toLp 2 (formValue q he x.1, WithLp.toLp 2 x.2) := rfl

omit [Fintype ι] in
theorem injective_insertionValue [T2Space M] [SigmaCompactSpace M] :
    Function.Injective (insertionValue ι he q) := fun x y h => by
  have h1 := congrArg WithLp.ofLp h
  exact Prod.ext (injective_formValue (congrArg Prod.fst h1))
    (congrArg WithLp.ofLp (congrArg Prod.snd h1))

namespace InsertionSpace

/-- The difference of two solutions with insertions. -/
def difference {P : Λ → Perturbation (I := I) e q} {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ}
    {hC : C.IsFamily n F W φ} (z w : InsertionSpace he P A₀ hC) :
    Λ × WithLp 2 (Lp FormSpace 2 (frameVolume e) × PiLp 2 fun _ : ι => ℍ[ℝ]) :=
  ((z.solution.difference w.solution).1, WithLp.toLp 2 ((z.solution.difference w.solution).2,
    WithLp.toLp 2 fun i => frameCoordinates e (z.point i) (w.point i)))

variable {κ : Type*} [Fintype κ] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {P : ℝ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ}
  {W : ℝ → ι → κ' → M → ℝ} {φ : ℝ → ι → M → Φ} {hC : C.IsFamily n F W φ}
  (hP : IsPerturbationPath P Q c) (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- The solutions with insertions near `z` are given by small common zeros. -/
private theorem eventually_exists_frameShift {z : InsertionSpace he P A₀ hC}
    {U₀ : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he)}
    {χ₀ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀}
    (h : Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he) SolutionSpace.difference
      z.solution U₀ (z.solution.equation hP hN hA₀ ht.out hC₁ hd) χ₀)
    {N : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]))} (hN' : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ u ∈ N, z.solution.equation hP hN hA₀ ht.out hC₁ hd (u.1, u.2.1) = 0 ∧
      (∃ g : nearGauge e q A₀, g • χ₀ (u.1, u.2.1) = y.solution) ∧
        y.point = fun i => frameShift e (z.point i) (u.2.2 i) := by
  have hb : Continuous fun v : (ℝ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) =>
      (v.1.1, v.1.2, v.2) := by fun_prop
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hb.tendsto 0 hN')
  have h1 := isInducing.continuous.tendsto z
  filter_upwards [((continuous_fst.tendsto _).comp h1).eventually
      (h.absorbing _ (Metric.ball_mem_nhds 0 hε)), eventually_all.2 fun i =>
        (((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp h1)).eventually
          (eventually_exists_frameShift_eq he (z.point i) (Metric.ball_mem_nhds 0 hε))]
    with y ⟨x, hx, hx0, hg⟩ hy
  choose ξ hξ hξy using hy
  refine ⟨(x.1, x.2, ξ), hεN (show (x, ξ) ∈ Metric.ball 0 ε from ?_), hx0, hg,
    funext fun i => (hξy i).symm⟩
  simp only [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, pi_norm_lt_iff hε] at hx hξ ⊢
  exact ⟨hx, hξ⟩

/-- **The common zeros of the equation and of the conditions** near a solution with insertions are a
chart for the classes of solutions with insertions near it. -/
theorem exists_isZeroChart (hdom : ∀ i, IsOpen (C.domain i)) {z : InsertionSpace he P A₀ hC}
    {U₀ : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he)}
    {χ₀ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀}
    (h : Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he) SolutionSpace.difference
      z.solution U₀ (z.solution.equation hP hN hA₀ ht.out hC₁ hd) χ₀)
    (hχ₀ : ∀ x ∈ U₀, z.solution.equation hP hN hA₀ ht.out hC₁ hd x = 0 →
      z.solution.IsTranslate x (χ₀ x))
    {V : (ℝ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) → ι → ℍ[ℝ] × Φ}
    (hV : ContDiffAt ℝ 1 V 0)
    (hVy : ∀ᶠ u in 𝓝 0, z.solution.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 →
      ∀ y, z.solution.IsTranslate u.1 y → V u = (C.vary (W y.time) (φ y.time)).value q y.form
        fun i => frameShift e (z.point i) (u.2 i)) :
    ∃ (U : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])))
      (χ : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
        InsertionSpace he P A₀ hC),
      Invariance.IsZeroChart (nearGauge e q A₀) (fun y w => edist y.solution w.solution)
        (insertionValue ι he q) difference z U (fun u =>
          (z.solution.equation hP hN hA₀ ht.out hC₁ hd (u.1, u.2.1), V ((u.1, u.2.1), u.2.2))) χ ∧
      ∀ u ∈ U, z.solution.equation hP hN hA₀ ht.out hC₁ hd (u.1, u.2.1) = 0 →
        V ((u.1, u.2.1), u.2.2) = 0 → z.solution.IsTranslate (u.1, u.2.1) (χ u).solution ∧
          (χ u).point = fun i => frameShift e (z.point i) (u.2.2 i) := by
  classical
  set Ψ₀ := z.solution.equation hP hN hA₀ ht.out hC₁ hd
  set a : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
    (ℝ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) := fun u =>
      ((u.1, u.2.1), u.2.2) with ha
  have hac : Continuous a := by fun_prop
  have ha0 : Tendsto a (𝓝 0) (𝓝 0) := hac.tendsto 0
  have hai : ∀ i, Tendsto (fun u => (a u).2 i) (𝓝 0) (𝓝 0) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp ha0)
  choose T hT hTd using fun i => exists_hasFDerivAt_frameCoordinates he (z.point i)
  have hgood : ∀ᶠ u in 𝓝 0, (a u).1 ∈ U₀ ∧ ContDiffAt ℝ 1 V (a u) ∧
      (Ψ₀ (a u).1 = 0 → ∀ y, z.solution.IsTranslate (a u).1 y →
        V (a u) = (C.vary (W y.time) (φ y.time)).value q y.form
          fun i => frameShift e (z.point i) ((a u).2 i)) ∧
      ∀ i, ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e (z.point i)) ((a u).2 i) ∧
        frameShift e (z.point i) ((a u).2 i) ∈ C.domain i ∧
        frameCoordinates e (z.point i) (frameShift e (z.point i) ((a u).2 i)) = (a u).2 i ∧
        HasFDerivAt (fun η => frameCoordinates e (frameShift e (z.point i) ((a u).2 i))
          (frameShift e (z.point i) η)) (T i ((a u).2 i)) ((a u).2 i) := by
    refine (ha0.eventually ((continuous_fst.tendsto _).eventually
      (h.isOpen.mem_nhds h.zero_mem))).and ((ha0.eventually (hV.eventually (by simp))).and
        ((ha0.eventually hVy).and (eventually_all.2 fun i => ?_)))
    have h1 := eventually_contMDiffAt_frameShift (e := e) (x := z.point i)
    have h2 : ∀ᶠ ξ in 𝓝 0, frameShift e (z.point i) ξ ∈ C.domain i :=
      h1.self_of_nhds.continuousAt.eventually ((hdom i).mem_nhds
        (by simpa using z.mem_domain i))
    exact (hai i).eventually
      (h1.and (h2.and ((eventually_frameCoordinates_frameShift he _).and (hTd i))))
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 hgood
  -- the solutions
  have hsol : ∀ u ∈ U, Ψ₀ (a u).1 = 0 → V (a u) = 0 → ∃ w : InsertionSpace he P A₀ hC,
      w.solution = χ₀ (a u).1 ∧ w.point = fun i => frameShift e (z.point i) (u.2.2 i) :=
    fun u hu h0 hV0 => ⟨⟨χ₀ (a u).1, fun i => frameShift e (z.point i) (u.2.2 i),
      fun i => ((hU u hu).2.2.2 i).2.1,
      ((hU u hu).2.2.1 h0 _ (hχ₀ _ (hU u hu).1 h0)).symm.trans hV0⟩, rfl, rfl⟩
  set χ : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
      InsertionSpace he P A₀ hC := fun u =>
    if h : ∃ w : InsertionSpace he P A₀ hC, w.solution = χ₀ (a u).1 ∧
      w.point = fun i => frameShift e (z.point i) (u.2.2 i) then h.choose else z with hχdef
  have hχ : ∀ u ∈ U, Ψ₀ (a u).1 = 0 → V (a u) = 0 → (χ u).solution = χ₀ (a u).1 ∧
      (χ u).point = fun i => frameShift e (z.point i) (u.2.2 i) := fun u hu h0 hV0 => by
    have h1 := hsol u hu h0 hV0
    simp only [hχdef, dif_pos h1]
    exact h1.choose_spec
  have hV0 : V 0 = 0 := by
    refine (hVy.self_of_nhds h.map_zero _ z.solution.isTranslate_zero).trans ?_
    simpa using z.value_eq_zero
  have hχ0 : χ 0 = z := by
    obtain ⟨h1, h2⟩ := hχ 0 h0U h.map_zero hV0
    refine InsertionSpace.ext (h1.trans h.centre) (h2.trans ?_)
    simp
  refine ⟨U, χ, ⟨hUo, h0U, ?_, Prod.ext h.map_zero hV0, hχ0, fun u hu h0 => ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun u hu h0 hV0 => ?_⟩
  · exact fun u hu => (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hU u hu).1)).comp u
      (contDiff_fst.prodMk contDiff_snd.fst).contDiffAt).prodMk ((hU u hu).2.1.comp u
        ((contDiff_fst.prodMk contDiff_snd.fst).prodMk
          contDiff_snd.snd).contDiffAt)).contDiffWithinAt
  · show (z.solution.difference (χ u).solution).1 = u.1
    rw [(hχ u hu (congrArg Prod.fst h0) (congrArg Prod.snd h0)).1]
    exact h.fst_eq _ (hU u hu).1 (congrArg Prod.fst h0)
  · refine isInducing.continuousOn_iff.2 (ContinuousOn.congr (f := fun u =>
      (χ₀ (a u).1, fun i => frameShift e (z.point i) (u.2.2 i))) ?_ fun u hu => ?_)
    · refine (h.continuousOn.comp (hac.fst).continuousOn fun u hu =>
        ⟨(hU u hu.1).1, congrArg Prod.fst hu.2⟩).prodMk (continuousOn_pi.2 fun i u hu => ?_)
      exact (((hU u hu.1).2.2.2 i).1.continuousAt.comp (f := fun u => (a u).2 i)
        ((continuous_apply i).comp hac.snd).continuousAt).continuousWithinAt
    · obtain ⟨h1, h2⟩ := hχ u hu.1 (congrArg Prod.fst hu.2) (congrArg Prod.snd hu.2)
      exact Prod.ext h1 h2
  · obtain ⟨K, hK⟩ := h.dist_le
    refine ⟨K, fun u hu u' hu' h0 h0' => ?_⟩
    show edist (χ u).solution (χ u').solution ≤ _
    rw [(hχ u hu (congrArg Prod.fst h0) (congrArg Prod.snd h0)).1,
      (hχ u' hu' (congrArg Prod.fst h0') (congrArg Prod.snd h0')).1]
    refine (hK _ (hU u hu).1 _ (hU u' hu').1 (congrArg Prod.fst h0)
      (congrArg Prod.fst h0')).trans (mul_le_mul' le_rfl (max_le (le_max_left _ _) ?_))
    exact (le_max_left _ _).trans (le_max_right (edist u.1 u'.1) _)
  · obtain ⟨m₀, hm₀, hm₀D⟩ := h.hasFDerivWithinAt
    have hsub : ∀ u ∈ {u : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) |
        (Ψ₀ (u.1, u.2.1), V ((u.1, u.2.1), u.2.2)) = 0}, (u.1, u.2.1) ∈ {x | Ψ₀ x = 0} :=
      fun u hu => congrArg Prod.fst hu
    refine ⟨fun u => prodMapL2 (m₀ (a u).1) (.pi fun i => T i ((a u).2 i) ∘L .proj i), ?_,
      fun u hu h0 => ?_⟩
    · refine tendsto_prodMapL2 (hm₀.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) fun i =>
        ((hT i).comp (hai i)).mono_left nhdsWithin_le_nhds
      · exact ((continuous_fst.tendsto _).comp ha0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu using hsub u hu
    · have h1 := hasFDerivWithinAt_pair hsub (hm₀D _ (hU u hu).1 (congrArg Prod.fst h0))
        fun i => ((hU u hu).2.2.2 i).2.2.2
      have h2 : ∀ v ∈ U, (Ψ₀ (a v).1, V (a v)) = 0 → (χ u).difference (χ v) =
          (((χ₀ (a u).1).difference (χ₀ (a v).1)).1, WithLp.toLp 2
            (((χ₀ (a u).1).difference (χ₀ (a v).1)).2, WithLp.toLp 2 fun i =>
              frameCoordinates e (frameShift e (z.point i) ((a u).2 i))
                (frameShift e (z.point i) (v.2.2 i)))) := fun v hv h3 => by
        obtain ⟨h4, h5⟩ := hχ u hu (congrArg Prod.fst h0) (congrArg Prod.snd h0)
        obtain ⟨h6, h7⟩ := hχ v hv (congrArg Prod.fst h3) (congrArg Prod.snd h3)
        rw [difference, h4, h5, h6, h7]
      refine h1.congr_of_eventuallyEq ?_ (h2 u hu h0)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hu)]
        with v h3 hv using h2 v hv h3
  · intro N hN'
    filter_upwards [z.eventually_exists_frameShift hP hN hA₀ hC₁ hd h
      (inter_mem hN' (hUo.mem_nhds h0U))] with y ⟨u, hu, hu0, ⟨g, hg⟩, hy⟩
    have h1 : V (a u) = 0 := by
      rw [(hU u hu.2).2.2.1 hu0 _ (hχ₀ _ (hU u hu.2).1 hu0), ← hy, eq_inv_smul_iff.2 hg]
      exact hC.value_gaugeTransform_eq_zero ht.out he y.solution.isSolution.isConnection
        ((g⁻¹)⁻¹).2.1 y.value_eq_zero
    obtain ⟨h2, h3⟩ := hχ u hu.2 hu0 h1
    exact ⟨u, hu.1, Prod.ext hu0 h1, g, InsertionSpace.ext
      ((congrArg (g • ·) h2).trans hg) (h3.trans hy.symm)⟩
  · intro u hu u' hu' h0 h0' hg
    obtain ⟨h1, h2⟩ := hχ u hu (congrArg Prod.fst h0) (congrArg Prod.snd h0)
    obtain ⟨h3, h4⟩ := hχ u' hu' (congrArg Prod.fst h0') (congrArg Prod.snd h0')
    obtain ⟨h5, h6⟩ := exists_smul_eq_iff.1 hg
    have h7 := h.injective _ (hU u hu).1 _ (hU u' hu').1 (congrArg Prod.fst h0)
      (congrArg Prod.fst h0') (by rwa [h1, h3] at h5)
    have h8 : u.2.2 = u'.2.2 := funext fun i => by
      rw [h2, h4] at h6
      have h9 := ((hU u hu).2.2.2 i).2.2.1
      have h10 := ((hU u' hu').2.2.2 i).2.2.1
      exact h9.symm.trans ((congrArg (frameCoordinates e (z.point i)) (congrFun h6 i)).trans h10)
    exact Prod.ext (Prod.ext_iff.1 h7).1 (Prod.ext (Prod.ext_iff.1 h7).2 h8)
  · obtain ⟨h1, h2⟩ := hχ u hu h0 hV0
    exact ⟨h1 ▸ hχ₀ _ (hU u hu).1 h0, h2⟩

end InsertionSpace

end FurtherProofs.PropertyP
