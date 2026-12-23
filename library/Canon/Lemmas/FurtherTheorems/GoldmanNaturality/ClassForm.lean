/-
The cup product of cocycles on a fundamental cycle, at all representations of a surface group.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Lemmas.Checks.CharacterVariety.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.PairingAt
import Canon.FurtherTheorems.GoldmanNaturality.SymplecticStructure

/-!
# Goldman's form on all classes of representations

A Lie group with an invariant form on its Lie algebra is given.  For a closed oriented surface of
positive genus, the cup product of cocycles on a fundamental cycle is a symplectic structure on the
whole space of classes of representations.

* At each representation its radical consists of the coboundaries, so that it descends to a
  nondegenerate form on the first cohomology.
* It does not change under conjugation, and the adjoint action is continuous in the group element.
* Along a smooth family of representations it is a form whose cyclic sum of derivatives is zero.

## Main results

* `FurtherTheorems.GoldmanNaturality.extDeriv_eq_zero_of_cyclic`
* `FurtherTheorems.GoldmanNaturality.isSymplecticStructure_of_isFundamentalGroupCycle`
-/

open Filter Function Goldman groupCohomology LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

/-- An alternating pairing descends along a surjection whose kernel is its radical, and becomes
nondegenerate. -/
theorem exists_nondegenerate_of_radical {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {b : LinearMap.BilinForm ℝ V} (hb : b.IsAlt) {q : V →ₗ[ℝ] W}
    (hq : Surjective q) (hr : ∀ u, (∀ v, b u v = 0) ↔ q u = 0) :
    ∃ β : LinearMap.BilinForm ℝ W, β.IsAlt ∧ β.Nondegenerate ∧ ∀ u v, β (q u) (q v) = b u v := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have hl : ∀ u v, b (s (q u)) v = b u v := fun u v => by
    have h := (hr (s (q u) - u)).2 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _) v
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  have hβ : ∀ u v, b (s (q u)) (s (q v)) = b u v := fun u v => by
    rw [hl, ← hb.neg_eq, hl, hb.neg_eq]
  have halt : (b.compl₁₂ s s).IsAlt := fun y => hb (s y)
  refine ⟨b.compl₁₂ s s, halt, halt.isRefl.nondegenerate_iff_separatingLeft.2 fun y hy => ?_, hβ⟩
  obtain ⟨u, rfl⟩ := hq y
  exact (hr u).1 fun v => (hβ u v).symm.trans (hy (q v))

/-- A field of two-forms is closed at a point at which the derivatives of its values have cyclic sum
zero. -/
theorem extDeriv_eq_zero_of_cyclic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {η : P → P [⋀^Fin 2]→L[ℝ] ℝ} {y : P} (hη : DifferentiableAt ℝ η y)
    (h : ∀ a b d, fderiv ℝ (fun z => η z ![b, d]) y a + fderiv ℝ (fun z => η z ![d, a]) y b +
      fderiv ℝ (fun z => η z ![a, b]) y d = 0) : extDeriv η y = 0 := by
  ext v
  have hs : (fun z => η z ![v 2, v 0]) = fun z => -η z ![v 0, v 2] := funext fun z =>
    (congrArg (η z) (funext fun i => by fin_cases i <;> rfl)).trans
      ((η z).toAlternatingMap.map_swap ![v 0, v 2] (zero_ne_one (α := Fin 2)))
  have hv := h (v 0) (v 1) (v 2)
  rw [hs, fderiv_fun_neg] at hv
  have hr : ∀ i : Fin 3, i.removeNth v = ![![v 1, v 2], ![v 0, v 2], ![v 0, v 1]] i := fun i =>
    funext fun j => by fin_cases i <;> fin_cases j <;> rfl
  rw [extDeriv_apply hη, Fin.sum_univ_three, hr, hr, hr]
  simpa using hv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type u} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]

/-- The adjoint action of a Lie group depends continuously on the group element. -/
theorem continuousAt_chartAd (k : G) : ContinuousAt (chartAd 𝓘(ℝ, E) : G → E →L[ℝ] E) k := by
  have h := (contDiffAt_chartAd 𝓘(ℝ, E) (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞)
    k |>.contMDiffAt (extChartAt_target_mem_nhds k))).continuousAt
  refine (h.comp (continuousAt_extChartAt (I := 𝓘(ℝ, E)) k)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) k] with l hl
  exact congrArg _ ((extChartAt 𝓘(ℝ, E) k).left_inv hl)

variable {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)

include hB in
/-- The cup products of sequences of cochains that converge after conjugation converge. -/
theorem tendsto_cupSum_of_conj (c : π × π →₀ ℤ) {k : ℕ → G} {φ : ℕ → π →* G} {φ₀ : π →* G}
    {u v : ℕ → π → E} {u₀ v₀ : π → E}
    (hφ : ∀ γ, Tendsto (fun n => k n * φ n γ * (k n)⁻¹) atTop (𝓝 (φ₀ γ)))
    (hu : ∀ γ, Tendsto (fun n => chartAd 𝓘(ℝ, E) (k n) (u n γ)) atTop (𝓝 (u₀ γ)))
    (hv : ∀ γ, Tendsto (fun n => chartAd 𝓘(ℝ, E) (k n) (v n γ)) atTop (𝓝 (v₀ γ))) :
    Tendsto (fun n => cupSum B (φ n) c (u n) (v n)) atTop (𝓝 (cupSum B φ₀ c u₀ v₀)) := by
  refine Tendsto.congr (fun n => cupSum_conj hB (k n) c (u n) (v n)) ?_
  have happ := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous
  have hBc : Continuous fun z : E × E => B z.1 z.2 := B.isBoundedBilinearMap.continuous
  exact tendsto_finsetSum _ fun ab _ => Tendsto.const_mul _ <|
    (hBc.tendsto _).comp <| (hu ab.1).prodMk_nhds <| (happ.tendsto _).comp <|
      Tendsto.prodMk_nhds ((continuousAt_chartAd _).tendsto.comp (hφ ab.1)) (hv ab.2)

include hB in
/-- Along a smooth family of representations the cup products of the variations, evaluated on a
two-cycle, are a smooth closed two-form. -/
theorem exists_closed_twoForm (hsym : ∀ a b : E, B a b = B b a) {c : π × π →₀ ℤ}
    (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Set P}
    (hV : IsOpen V) {ρ : P → π →* G}
    (hρ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) V) :
    ∃ η : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η V ∧ (∀ y ∈ V, extDeriv η y = 0) ∧
      ∀ y ∈ V, ∀ a b, η y ![a, b] =
        cupSum B (ρ y) c (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun z => ρ z γ) y a)
          fun γ => rightLogDeriv 𝓘(ℝ, E) (fun z => ρ z γ) y b := by
  have hat : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun z => ρ z γ) y := fun y hy γ =>
    (hρ γ).contMDiffAt (hV.mem_nhds hy)
  let f (y a b : P) : ℝ := ∑ i ∈ c.support, (c i : ℝ) * cupForm 𝓘(ℝ, E) B ρ i.1 i.2 y a b
  have hf : ∀ y ∈ V, ∃ Ω : P [⋀^Fin 2]→L[ℝ] ℝ, ∀ a b, Ω ![a, b] = f y a b := fun y hy =>
    exists_twoForm (LinearMap.mk₂ ℝ (f y)
      (fun _ _ _ => by simp [f, cupForm, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [f, cupForm, Finset.mul_sum, mul_left_comm])
      (fun _ _ _ => by simp [f, cupForm, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [f, cupForm, Finset.mul_sum, mul_left_comm]))
      (sum_cupForm_swap 𝓘(ℝ, E) B hB hsym c.support _ _ _ hcyc (hat y hy))
  choose! η hη using hf
  have hnhds : ∀ y ∈ V, ∀ a b, (fun z => η z ![a, b]) =ᶠ[𝓝 y] fun z => f z a b := fun y hy a b =>
    eventually_of_mem (hV.mem_nhds hy) fun z hz => hη z hz a b
  have hs : ∀ y ∈ V, ContDiffAt ℝ ∞ η y := fun y hy => contDiffAt_twoForm fun a b =>
    ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun i _ => contDiffAt_const.mul <|
      (B.contDiff.contDiffAt.comp _ ((contDiffAt_rightLogDeriv _ (hat y hy i.1)).clm_apply
        contDiffAt_const)).clm_apply <| (contDiffAt_chartAd _ (hat y hy i.1)).clm_apply <|
          (contDiffAt_rightLogDeriv _ (hat y hy i.2)).clm_apply contDiffAt_const) (hnhds y hy a b)
  refine ⟨η, fun y hy => (hs y hy).contDiffWithinAt, fun y hy =>
    extDeriv_eq_zero_of_cyclic ((hs y hy).differentiableAt (by simp)) fun a b d => ?_, hη⟩
  rw [(hnhds y hy b d).fderiv_eq, (hnhds y hy d a).fderiv_eq, (hnhds y hy a b).fderiv_eq]
  exact cyclic_fderiv_sum_cupForm_eq_zero 𝓘(ℝ, E) B hB hsym c.support _ _ _ hcyc
    (eventually_of_mem (hV.mem_nhds hy) hat) a b d

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S}

/-- **Goldman's form on all classes of representations**: for a closed oriented surface of positive
genus the cup product, evaluated on a fundamental cycle, is a symplectic structure. -/
theorem isSymplecticStructure_of_isFundamentalGroupCycle [FiniteDimensional ℝ E] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c) :
    IsSymplecticStructure 𝓘(ℝ, E) fun φ => cupPairing 𝓘(ℝ, E) m.form φ c := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ
      (m.form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ))
  have hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b :=
    fun k a b => (congrArg₂ (fun s t : E => m.form s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (m.adjoint_invariant k a b)
  have hsym : ∀ a b : E, B a b = B b a := m.isSymm.eq
  have hlc : ∀ f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab = Finsupp.linearCombination ℤ f c := fun f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hcyc : ∀ h : (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
      ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h =>
    (hlc _).trans (hc.linearCombination_coboundary oS hS h)
  have hpair := isSymplecticPairingAt_of_handleSum (B := m.form) e (fun _ _ => rfl) hB hsym
    m.nondegenerate.1 hcyc hr fun f hf h1 => (hlc _).trans (hval c hc f hf h1)
  have hcup : ∀ (φ : (FundamentalGroup S x)ᵐᵒᵖ →* G) (u v : (FundamentalGroup S x)ᵐᵒᵖ → E),
      cupPairing 𝓘(ℝ, E) m.form φ c u v = cupSum B φ c u v := fun φ u v =>
    Finset.sum_congr rfl fun ab _ => (zsmul_eq_mul _ _).trans <|
      congrArg (fun z : E => (c ab : ℝ) * B (u ab.1) z) (adRepresentation_apply (φ ab.1) (v ab.2))
  refine ⟨fun φ => ?_, fun k φ φ₀ u v u₀ v₀ hφ hu hv => ?_, fun n V ρ hV hρ => ?_⟩
  · let b : LinearMap.BilinForm ℝ (cocycles₁ (adRep ℝ E φ)) :=
      LinearMap.mk₂ ℝ (fun u v => cupSum B φ c (cocycleValues φ u) (cocycleValues φ v))
        (fun _ _ _ => by rw [map_add, cupSum_add_left])
        (fun _ _ _ => by rw [map_smul, cupSum_smul_left, smul_eq_mul])
        (fun _ _ _ => by rw [map_add, cupSum_add_right])
        (fun _ _ _ => by rw [map_smul, cupSum_smul_right, smul_eq_mul])
    have hb : ∀ u v, b u v = cupPairing 𝓘(ℝ, E) m.form φ c u v := fun u v => (hcup φ u v).symm
    obtain ⟨β, h1, h2, h3⟩ := exists_nondegenerate_of_radical (b := b)
      (fun u => (hb u u).trans (hpair φ u).1)
      ((ModuleCat.epi_iff_surjective (H1π (adRep ℝ E φ))).1 inferInstance) fun u =>
        ((forall_congr' fun v => by rw [hb u v]).trans (hpair φ u).2).trans <|
          (exists_congr fun X => forall_congr' fun γ => Eq.congr_right <|
            congrArg (fun z : E => z - X) (adRepresentation_apply (φ γ) X)).trans
              (H1π_eq_zero_iff_cocycleValues u).symm
    exact ⟨β, h1, h2, fun u v => (h3 u v).trans (hb u v)⟩
  · exact ((tendsto_cupSum_of_conj hB c (u := fun n => cocycleValues (φ n) (u n))
      (v := fun n => cocycleValues (φ n) (v n)) hφ
      (fun γ => (hu γ).congr fun n => adRepresentation_apply (k n) (@id E (u n γ)))
      fun γ => (hv γ).congr fun n => adRepresentation_apply (k n) (@id E (v n γ))).congr fun n =>
        (hcup (φ n) _ _).symm).trans_eq (congrArg 𝓝 (hcup φ₀ _ _).symm)
  · obtain ⟨η, h1, h2, h3⟩ := exists_closed_twoForm hB hsym hcyc hV hρ
    refine ⟨η, h1, h2, fun y hy a b => (h3 y hy a b).trans ((hcup _ _ _).trans ?_).symm⟩
    have hat := fun γ => (hρ γ).contMDiffAt (hV.mem_nhds hy)
    exact congrArg₂ (cupSum B (ρ y) c) (funext (Checks.LiouvilleMeasure.velocity_line hat a))
      (funext (Checks.LiouvilleMeasure.velocity_line hat b))

end FurtherTheorems.GoldmanNaturality
