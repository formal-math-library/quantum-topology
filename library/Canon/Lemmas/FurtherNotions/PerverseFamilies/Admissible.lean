/-
The functions of a holomorphic family of charts are equivalent.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart
import Canon.Lemmas.FurtherNotions.ChartChains.Chain
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientFamilies
import Canon.Lemmas.FurtherNotions.PerverseFamilies.SymplecticFamilies
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Uniqueness

/-!
# Equivalences between the functions of a family of charts

Near a critical point the functions of a holomorphic family of `L₀`-charts are one function in
different coordinates, which agree on the zero section with the changes of charts up to the ideal of
the partial derivatives.
-/

noncomputable section

namespace FurtherNotions.PerverseFamilies

/-!
### Equivalences of functions along a family of symplectic maps

The functions `F (t, ·)` of a holomorphic family, whose graphs of differentials are exchanged by
symplectic maps which keep the zero section, are equivalent to one of them: `F (t₀, ψ z) = F z`.
The change of coordinates `ψ` agrees with the symplectic map on the zero section up to the ideal of
the partial derivatives.

#### Main results

* `FurtherNotions.PerverseFamilies.exists_admissible`: the change of coordinates.
-/

section Admissible

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {d n : ℕ} {F : Coord d × Coord n → ℂ} {t₀ : Coord d} {q₀ : Coord n}
  {Ψ : Coord d × (Coord n × Coord n) → Coord n × Coord n}

/-- The double sum of the products `v i * B i j * v j` is the dot product of `v` with the matrix
applied to `v`. -/
theorem sum_sum_eq_dotProduct (v : Fin n → ℂ) (B : Fin n → Fin n → ℂ) :
    ∑ i, ∑ j, v i * B i j * v j = v ⬝ᵥ of B *ᵥ v := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, of_apply]

/-- **The functions of a holomorphic family of charts are equivalent.** If symplectic maps keep the
zero section and take the graphs of the differentials of a family of functions to that of one of
them, there are changes of coordinates between the functions which agree with these maps on the zero
section up to the ideal of the partial derivatives. -/
theorem exists_admissible (hF : AnalyticAt ℂ F (t₀, q₀)) (hη : gradient F (t₀, q₀) = 0)
    (hΨ : AnalyticAt ℂ Ψ (t₀, (q₀, 0)))
    (hsymp : ∀ᶠ a in 𝓝 (t₀, (q₀, (0 : Coord n))), ∀ u v : Coord n × Coord n,
      canonicalForm (fderiv ℂ Ψ a (0, u)) (fderiv ℂ Ψ a (0, v)) = canonicalForm u v)
    (hid : ∀ᶠ y in 𝓝 (q₀, (0 : Coord n)), Ψ (t₀, y) = y)
    (hzero : ∀ᶠ z in 𝓝 (t₀, q₀), (Ψ (z.1, (z.2, 0))).2 = 0)
    (hgraph : ∀ᶠ z in 𝓝 (t₀, q₀), (Ψ (z.1, (z.2, gradient F z))).2 =
      gradient F (t₀, (Ψ (z.1, (z.2, gradient F z))).1))
    {σ : Coord d → Coord n} (hσ : ContinuousAt σ t₀) (hσ0 : σ t₀ = q₀)
    (hσF : ∀ᶠ t in 𝓝 t₀, gradient F (t, σ t) = 0 ∧
      F (t, σ t) = F (t₀, (Ψ (t, (σ t, 0))).1)) :
    ∃ (ψ : Coord d × Coord n → Coord n) (A : Coord d × Coord n → Fin n → Fin n → ℂ),
      AnalyticAt ℂ ψ (t₀, q₀) ∧ AnalyticAt ℂ A (t₀, q₀) ∧ (∀ᶠ q in 𝓝 q₀, ψ (t₀, q) = q) ∧
        ∀ᶠ z in 𝓝 (t₀, q₀), F (t₀, ψ z) = F z ∧
          ψ z = (Ψ (z.1, (z.2, 0))).1 + of (A z) *ᵥ gradient F z := by
  obtain ⟨N, hN, hN0, hFN⟩ := exists_potential_eq hF hη hΨ hsymp hid hzero hgraph hσ hσ0 hσF
  obtain ⟨C, hC, hC0, hCe⟩ := exists_rightEquivalence hF
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hL : AnalyticAt ℂ (fun z : (Coord d × Coord n) × Coord n => Ψ (z.1.1, (z.1.2, z.2)))
      ((t₀, q₀), 0) := hΨ.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  obtain ⟨M, hM, hM0, hMe⟩ := exists_mulVec (analyticAt_snd.comp hL)
  obtain ⟨M', hM', -, hMe'⟩ := exists_mulVec (analyticAt_fst.comp hL)
  -- the functions along the graphs
  have hg : AnalyticAt ℂ (fun z => (z, gradient F z)) (t₀, q₀) :=
    analyticAt_id.prod (analyticAt_gradient hF)
  have hg0 : ((t₀, q₀), gradient F (t₀, q₀)) = ((t₀, q₀), 0) := by rw [hη]
  have hM1 : M ((t₀, q₀), gradient F (t₀, q₀)) = 1 := by
    have h1 : Tendsto (fun p : Coord n => (q₀, p)) (𝓝 0) (𝓝 (q₀, 0)) :=
      (Continuous.prodMk_right q₀).tendsto 0
    have h2 := (hasFDerivAt_fibre (analyticAt_snd.comp hL).differentiableAt).unique
      ((hasFDerivAt_id (0 : Coord n)).congr_of_eventuallyEq
        ((h1.eventually hid).mono fun p hp => congrArg Prod.snd hp))
    refine ext_of_mulVec_single fun i => ?_
    rw [hg0, hM0, one_mulVec]
    exact congrArg (fun l => l (Pi.single i 1)) h2
  let Q : Coord d × Coord n → Coord n := fun z => (Ψ (z.1, (z.2, gradient F z))).1
  have hQ : AnalyticAt ℂ Q (t₀, q₀) := (analyticAt_fst.comp hL).comp_of_eq hg hg0
  have hQ0 : Q (t₀, q₀) = q₀ := by simp only [Q, hη, hid.self_of_nhds]
  let J : Coord d × Coord n → Matrix (Fin n) (Fin n) ℂ := fun z =>
    Ring.inverse (M (z, gradient F z))
  have hJ : AnalyticAt ℂ J (t₀, q₀) := (analyticAt_inverse (𝕜 := ℂ)
    (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)).comp_of_eq (hM.comp_of_eq hg hg0) hM1
  let e : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Fin n → Fin n → ℂ :=
    LinearMap.toContinuousLinearMap (ofLinearEquiv ℂ).symm.toLinearMap
  have he : ∀ X, of (e X) = X := fun X => rfl
  let B : Coord d × Coord n → Fin n → Fin n → ℂ := fun z =>
    e (-((J z)ᵀ * N (z, gradient F z) * J z))
  have hBe : ∀ z, of (B z) = -((J z)ᵀ * N (z, gradient F z) * J z) := fun z => he _
  have hB : AnalyticAt ℂ B (t₀, q₀) := (e.analyticAt _).comp
    (((ChartMonodromy.analyticAt_transpose hJ).mul (hN.comp_of_eq hg hg0)).mul hJ).neg
  have hB0 : ∀ z : Coord d × Coord n, z.1 = t₀ → B z = 0 := fun z hz => by
    simp only [B, hN0 (z, gradient F z) hz, Matrix.mul_zero, Matrix.zero_mul, neg_zero, map_zero]
  have hw : AnalyticAt ℂ (fun z => ((t₀, Q z), B z)) (t₀, q₀) :=
    (analyticAt_const.prod hQ).prod hB
  have hw0 : ((t₀, Q (t₀, q₀)), B (t₀, q₀)) = ((t₀, q₀), 0) := by rw [hQ0, hB0 _ rfl]
  have hCw := ChartMonodromy.analyticAt_of (hC.comp_of_eq hw hw0)
  refine ⟨fun z => Q z + of (C ((t₀, Q z), B z)) *ᵥ gradient F (t₀, Q z), fun z =>
    e (M' (z, gradient F z) + of (C ((t₀, Q z), B z)) * M (z, gradient F z)), ?_, ?_, ?_, ?_⟩
  · exact hQ.add (ChartMonodromy.analyticAt_mulVec hCw ((analyticAt_gradient hF).comp_of_eq
      (analyticAt_const.prod hQ) (by rw [hQ0])))
  · exact (e.analyticAt _).comp ((hM'.comp_of_eq hg hg0).add (hCw.mul (hM.comp_of_eq hg hg0)))
  · have h1 : Tendsto (fun q : Coord n => (t₀, q)) (𝓝 q₀) (𝓝 (t₀, q₀)) :=
      (Continuous.prodMk_right t₀).tendsto q₀
    have h2 : Tendsto (fun q => (q, gradient F (t₀, q))) (𝓝 q₀) (𝓝 (q₀, 0)) := by
      have := tendsto_id.prodMk_nhds ((analyticAt_gradient hF).continuousAt.tendsto.comp h1)
      rwa [hη] at this
    filter_upwards [h1.eventually hC0, h2.eventually hid] with q h3 h4
    have h5 : Q (t₀, q) = q := congrArg Prod.fst h4
    rw [h5, hB0 _ rfl, h3, of_zero, zero_mulVec, add_zero]
  · have h1 : Tendsto (fun z => (z, gradient F z)) (𝓝 (t₀, q₀)) (𝓝 ((t₀, q₀), 0)) := by
      have := hg.continuousAt.tendsto
      rwa [hη] at this
    have h2 : Tendsto (fun z => ((t₀, Q z), B z)) (𝓝 (t₀, q₀)) (𝓝 ((t₀, q₀), 0)) := by
      have := hw.continuousAt.tendsto
      rwa [hw0] at this
    have h3 : ∀ᶠ z in 𝓝 (t₀, q₀), IsUnit (M (z, gradient F z)) :=
      (hM.comp_of_eq hg hg0).continuousAt.eventually
        (Units.isOpen.mem_nhds (show IsUnit (M _) from hM1 ▸ isUnit_one))
    filter_upwards [hFN, h2.eventually hCe, h1.eventually hMe, h1.eventually hMe', hgraph, hzero,
      h3] with z h4 h5 h6 h7 h8 h9 h10
    have h11 : gradient F (t₀, Q z) = M (z, gradient F z) *ᵥ gradient F z :=
      h8.symm.trans (h6.trans ((congrArg (· + M (z, gradient F z) *ᵥ gradient F z) h9).trans
        (zero_add _)))
    have h12 : J z *ᵥ gradient F (t₀, Q z) = gradient F z := by
      rw [h11, mulVec_mulVec, Ring.inverse_mul_cancel _ h10, one_mulVec]
    refine ⟨?_, ?_⟩
    · have h13 := h5.trans (congrArg (F (t₀, Q z) + ·) (sum_sum_eq_dotProduct _ (B z)))
      rw [hBe z, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, h12, ← sub_eq_add_neg] at h13
      exact h13.trans h4.symm
    · have h13 : Q z = (Ψ (z.1, (z.2, 0))).1 + M' (z, gradient F z) *ᵥ gradient F z := h7
      rw [he, add_mulVec, ← mulVec_mulVec, ← h11, ← add_assoc, ← h13]

end Admissible

/-!
### The functions of a family of charts

The charts of a holomorphic family of `L₀`-charts differ by symplectic changes of coordinates, which
keep the zero section and exchange the graphs of the differentials of the functions.  So near a
critical point all functions of the family are the function for one parameter in other coordinates.

#### Main definitions

* `FurtherNotions.PerverseFamilies.familyTransition F t₀`: the changes of coordinates.

#### Main results

* `FurtherNotions.PerverseFamilies.exists_admissible_of_family`: the equivalence of functions.
-/

section FamilyAdmissible

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d)

/-- The changes of coordinates from the charts of a family to that for the parameter `t₀`. -/
def familyTransition (t₀ : Coord d) (a : Coord d × (Coord n × Coord n)) : Coord n × Coord n :=
  ChartChains.transition (F.chart a.1) (F.chart t₀) a.2

variable {F} {t₀ : Coord d} {a : Coord d × (Coord n × Coord n)}

/-- The changes of coordinates are analytic, in the parameters and the coordinates together,
wherever both charts are defined. -/
theorem analyticAt_familyTransition (ha : a.2 ∈ (F.chart a.1).toChart.target)
    (ha' : (F.chart a.1).toChart.symm a.2 ∈ (F.chart t₀).toChart.source) :
    AnalyticAt ℂ (familyTransition F t₀) a := by
  have h1 := (contMDiffOn_of_mem_maximalAtlas (F.chart t₀).mem_maximalAtlas).contMDiffAt
    ((F.chart t₀).toChart.open_source.mem_nhds ha')
  have h2 := (F.contMDiffOn_symm a ha).contMDiffAt (F.isOpen_target.mem_nhds ha)
  exact (contMDiffAt_iff_contDiffAt.1 (h1.comp a h2)).analyticAt

/-- The changes of coordinates are symplectic. -/
theorem canonicalForm_fderiv_familyTransition (ha : a.2 ∈ (F.chart a.1).toChart.target)
    (ha' : (F.chart a.1).toChart.symm a.2 ∈ (F.chart t₀).toChart.source)
    (u v : Coord n × Coord n) :
    canonicalForm (fderiv ℂ (familyTransition F t₀) a (0, u))
      (fderiv ℂ (familyTransition F t₀) a (0, v)) = canonicalForm u v := by
  have h := ChartChains.fderiv_apply_inr (analyticAt_familyTransition ha ha').differentiableAt
    (ChartChains.analyticAt_transition ha ha').differentiableAt.hasFDerivAt
  rw [h, h, ChartChains.canonicalForm_fderiv_transition ha ha']

/-- Over the base of the family, the partial derivatives of its function in the coordinates are the
differentials of the functions of the charts. -/
theorem gradient_potential {z : Coord d × Coord n} (hz : z ∈ F.base) :
    gradient F.potential z = differential (F.chart z.1).potential z.2 :=
  funext fun i => (F.differential_potential hz i).symm

/-- **The functions of a family of charts are equivalent near a critical point**, by changes of
coordinates `ψ` which agree with the changes of charts on `L₀` up to the ideal of the partial
derivatives. -/
theorem exists_admissible_of_family {z₀ : F.base} (hz₀ : z₀ ∈ F.critical) :
    ∃ (ψ : Coord d × Coord n → Coord n) (A : Coord d × Coord n → Fin n → Fin n → ℂ),
      AnalyticAt ℂ ψ z₀ ∧ AnalyticAt ℂ A z₀ ∧ (∀ᶠ q in 𝓝 z₀.1.2, ψ (z₀.1.1, q) = q) ∧
        ∀ᶠ z in 𝓝 z₀.1, F.potential (z₀.1.1, ψ z) = F.potential z ∧
          ψ z = (familyTransition F z₀.1.1 (z.1, (z.2, 0))).1 +
            of (A z) *ᵥ gradient F.potential z := by
  obtain ⟨⟨t₀, q₀⟩, hz⟩ := z₀
  change differential (F.chart t₀).potential q₀ = 0 at hz₀
  have hq₀ : (q₀, (0 : Coord n)) ∈ (F.chart t₀).toChart.target := hz
  set p := (F.chart t₀).toChart.symm (q₀, 0) with hp
  have hps : p ∈ (F.chart t₀).toChart.source := (F.chart t₀).toChart.map_target hq₀
  have hpe : (F.chart t₀).toChart p = (q₀, 0) := (F.chart t₀).toChart.right_inv hq₀
  have hT : ∀ᶠ a in 𝓝 (t₀, (q₀, (0 : Coord n))), a.2 ∈ (F.chart a.1).toChart.target ∧
      (F.chart a.1).toChart.symm a.2 ∈ (F.chart t₀).toChart.source :=
    (F.isOpen_target.eventually_mem hq₀).and ((F.contMDiffOn_symm.continuousOn.continuousAt
      (F.isOpen_target.mem_nhds hq₀)).eventually
        ((F.chart t₀).toChart.open_source.eventually_mem hps))
  have h0 : gradient F.potential (t₀, q₀) = 0 := (gradient_potential hz).trans hz₀
  have hF : AnalyticAt ℂ F.potential (t₀, q₀) := F.analyticOn_potential _ hz
  have hη : Tendsto (fun z => (z.1, (z.2, gradient F.potential z))) (𝓝 (t₀, q₀))
      (𝓝 (t₀, (q₀, 0))) := by
    have h := continuousAt_fst.prodMk
      (continuousAt_snd.prodMk (analyticAt_gradient hF).continuousAt)
    rwa [ContinuousAt, h0] at h
  have hσ : ContinuousAt (fun t => (F.chart t).toChart p) t₀ :=
    ((continuousOn_toChart F).continuousAt (x := (t₀, p)) ((isOpen_source F).mem_nhds hps)).comp
      (f := fun t => (t, p)) (by fun_prop)
  have hpL : p ∈ L.fst.carrier ∩ L.snd.carrier := F.symm_mem_inter ⟨⟨(t₀, q₀), hz⟩, hz₀⟩
  refine exists_admissible (F := F.potential) (Ψ := familyTransition F t₀)
    (σ := fun t => ((F.chart t).toChart p).1) hF h0
    (analyticAt_familyTransition hq₀ hps)
    (hT.mono fun a ha => canonicalForm_fderiv_familyTransition ha.1 ha.2)
    ?_ ?_ ?_ (continuousAt_fst.comp hσ) (congrArg Prod.fst hpe) ?_
  · filter_upwards [(F.chart t₀).toChart.open_target.mem_nhds hq₀] with y hy
    exact (F.chart t₀).toChart.right_inv hy
  · have h : Tendsto (fun z : Coord d × Coord n => (z.1, (z.2, (0 : Coord n)))) (𝓝 (t₀, q₀))
      (𝓝 (t₀, (q₀, 0))) := Continuous.tendsto (by fun_prop) _
    filter_upwards [h.eventually hT] with z h
    exact ((F.chart t₀).mem_fst_iff _ h.2).1 (F.zeroPoint ⟨z, h.1⟩).2
  · filter_upwards [hη.eventually hT, F.base.isOpen.eventually_mem hz] with z h h1
    have h2 : (t₀, (familyTransition F t₀ (z.1, (z.2, gradient F.potential z))).1) ∈ F.base :=
      (F.chart t₀).zero_mem _ ((F.chart t₀).toChart.map_source h.2)
    refine (((F.chart t₀).mem_snd_iff _ h.2).1 ?_).trans (gradient_potential h2).symm
    rw [gradient_potential h1]
    exact (F.graphPoint ⟨z, h1⟩).2
  · have h : ∀ᶠ t in 𝓝 t₀, p ∈ (F.chart t).toChart.source :=
      (Continuous.prodMk_left p).continuousAt.eventually ((isOpen_source F).mem_nhds hps)
    filter_upwards [h] with t ht
    have h1 : ((F.chart t).toChart p).2 = 0 := ((F.chart t).mem_fst_iff _ ht).1 hpL.1
    have h2 : (F.chart t).toChart p = (((F.chart t).toChart p).1, 0) := Prod.ext rfl h1
    have h3 : (((F.chart t).toChart p).1, (0 : Coord n)) ∈ (F.chart t).toChart.target :=
      h2 ▸ (F.chart t).toChart.map_source ht
    have h4 : differential (F.chart t).potential ((F.chart t).toChart p).1 = 0 :=
      (((F.chart t).mem_snd_iff _ ht).1 hpL.2).symm.trans h1
    have h5 : familyTransition F t₀ (t, (((F.chart t).toChart p).1, 0)) = (q₀, 0) := by
      rw [familyTransition, ChartChains.transition, ← h2, (F.chart t).toChart.left_inv ht,
        hpe]
    refine ⟨(gradient_potential h3).trans h4, ?_⟩
    rw [h5]
    exact ((F.chart t).potential_eq_zero _ h3 h4).trans
      ((F.chart t₀).potential_eq_zero _ hq₀ hz₀).symm

end FamilyAdmissible

end FurtherNotions.PerverseFamilies

end
