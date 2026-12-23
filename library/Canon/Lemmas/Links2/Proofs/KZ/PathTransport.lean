/-
The transport of the Knizhnik–Zamolodchikov form along a piecewise smooth path is its holonomy
series.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.KZ.LoopHolonomyEnveloping

/-!
# The transport of the Knizhnik–Zamolodchikov form and its holonomy series

For elements `T i j` of a complex algebra, `KZ.pathTransport T γ` is the transport of the form
`(2πi)⁻¹ ∑_{i < j} d log (z i - z j) T i j` along a path `γ` of configurations of `n` distinct
complex numbers: a product of series over the segments of a fine subdivision.  The official
`KZ.holonomySeries n c` is the series of the iterated integrals of the form whose coefficients are
the generators `t i j` of the Drinfeld–Kohno Lie algebra, with values in the degree completion of
its enveloping algebra.

## Main results

* `Published2.Links.KZ.exists_algHom_gen`: elements with the infinitesimal braid relations are the
  images of the generators under a homomorphism from the enveloping algebra.
* `Published2.Links.KZ.pathTransport_eq_map_holonomySeries`: under every such homomorphism the
  transport along a piecewise smooth path is the image of the holonomy series.
* `Published2.Links.KZ.pathTransport_gen`: for the generators the two are equal.
-/

open Set ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra _root_.KZ

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.KZ

section Words

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Type*}
  {η : P → E → E →L[ℂ] ℂ} {c : ℝ → E} {a : ℝ}

/-- The iterated integral of a word vanishes if one of its forms is zero. -/
theorem wordInt_eq_zero : ∀ {k : ℕ} {w : Fin k → P}, (∃ i, η (w i) = 0) → ∀ t,
    FlatTransport.wordInt η c a k w t = 0
  | 0, _, ⟨i, _⟩, _ => i.elim0
  | k + 1, w, ⟨i, hi⟩, t => by
    rw [FlatTransport.wordInt_succ]
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
    induction i using Fin.lastCases with
    | last => simp [hi]
    | cast i => simp [wordInt_eq_zero (w := Fin.init w) ⟨i, hi⟩ s]

end Words

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}

/-- Elements with the infinitesimal braid relations are the images of the generators of the
Drinfeld–Kohno Lie algebra under a homomorphism from its enveloping algebra. -/
theorem exists_algHom_gen (hsym : ∀ i j, T i j = T j i)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (h4T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j * (T i k + T j k) = (T i k + T j k) * T i j) :
    ∃ φ : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) →ₐ[ℂ] A,
      ∀ (i j : Fin n) (h : i ≠ j), φ (UniversalEnvelopingAlgebra.ι ℂ (gen ℂ i j h)) = T i j := by
  obtain ⟨ψ, hψ⟩ := exists_lieHom ℂ T (fun i j _ => hsym i j)
    (fun i j l m h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [Ring.lie_def, hcomm i j l m h₁ h₂ h₃ h₄ h₅ h₆, sub_self])
    (fun i j l h₁ h₂ h₃ => by rw [Ring.lie_def, h4T i j l h₁ h₂ h₃, sub_self])
  exact ⟨UniversalEnvelopingAlgebra.lift ℂ ψ, fun i j h => by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, hψ]⟩

/-- For a piecewise smooth path the elements `T i i` do not enter the transport. -/
theorem pathTransport_congr_offDiag {T' : Fin n → Fin n → A}
    (hT : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2) (distinctTuples n))
    (hT' : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T' p.1 p.2)
      (distinctTuples n))
    (h : ∀ i j, i ≠ j → T i j = T' i j) {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : FlatTransport.IsCurve (pathPoints γ) 0 1) : pathTransport T γ = pathTransport T' γ := by
  rw [pathTransport, pathTransport, configTransport, configTransport,
    hT.algTransport_eq_algSeries (isOpen_distinctTuples n) hγ (mapsTo_pathPoints γ _),
    hT'.algTransport_eq_algSeries (isOpen_distinctTuples n) hγ (mapsTo_pathPoints γ _)]
  refine PowerSeries.ext fun k => ?_
  simp only [FlatTransport.algSeries, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∃ i, (w i).1 = (w i).2
  · obtain ⟨i, hi⟩ := hw
    have h0 : pairForm (w i) = (0 : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] ℂ) :=
      funext fun z => ContinuousLinearMap.ext fun u => by simp [pairForm, hi]
    rw [wordInt_eq_zero ⟨i, h0⟩, zero_smul, zero_smul]
  · push Not at hw
    simp only [FlatTransport.wordProd, h _ _ (hw _)]

/-- A piecewise smooth path is a curve along which forms can be integrated. -/
theorem isCurve_pathPoints {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) : FlatTransport.IsCurve (pathPoints γ) 0 1 := by
  obtain ⟨N, τ, hτ, h0, h1, h⟩ := hγ
  have := FlatTransport.isCurve_of_contDiffOn_pieces (c := pathPoints γ)
    (τ := fun i => τ ⟨min i N, by omega⟩)
    (fun i j hij => hτ (Fin.mk_le_mk.2 (min_le_min_right N hij))) (N := N)
    (continuous_pathPoints γ).continuousOn fun i hi => ?_
  · have h1' : τ ⟨N, N.lt_succ_self⟩ = 1 := h1
    simpa [h0, h1'] using this
  · have h' := h ⟨i, hi⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h'
    simp only [Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    exact h'.of_le (WithTop.coe_le_coe.2 le_top)

/-- The form is flat if its coefficients are the images of the generators of the Drinfeld–Kohno Lie
algebra. -/
theorem isAlgFlat_of_algHom
    {φ : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) →ₐ[ℂ] A}
    (hφ : ∀ (i j : Fin n) (h : i ≠ j), φ (UniversalEnvelopingAlgebra.ι ℂ (gen ℂ i j h)) = T i j) :
    FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2) (distinctTuples n) := by
  have hφ' : ∀ i j, i ≠ j → T i j = φ (UniversalEnvelopingAlgebra.ι ℂ (genFamily ℂ i j)) :=
    fun i j h => by rw [genFamily_of_ne ℂ h, hφ]
  have hlie : ∀ a b : DrinfeldKohnoLieAlgebra ℂ n, ⁅a, b⁆ = 0 →
      φ (UniversalEnvelopingAlgebra.ι ℂ a) * φ (UniversalEnvelopingAlgebra.ι ℂ b) =
        φ (UniversalEnvelopingAlgebra.ι ℂ b) * φ (UniversalEnvelopingAlgebra.ι ℂ a) := by
    intro a b h
    have h' := congrArg (UniversalEnvelopingAlgebra.ι ℂ) h
    rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h'
    rw [← map_mul, h', map_mul]
  refine isAlgFlat_pairForm (fun i j => ?_) (fun i j k l h₁ h₂ h₃ h₄ h₅ h₆ => ?_)
    fun i j k h₁ h₂ h₃ => ?_
  · rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [hφ' i j h, hφ' j i h.symm, genFamily_comm]
  · rw [hφ' i j h₁, hφ' k l h₂]
    exact hlie _ _ (lie_genFamily_of_disjoint ℂ i j k l h₁ h₂ h₃ h₄ h₅ h₆)
  · rw [hφ' i j h₁, hφ' i k h₂, hφ' j k h₃, ← map_add, ← map_add]
    exact hlie _ _ (lie_genFamily_add ℂ i j k h₁ h₂ h₃)

/-- **The transport is the image of the holonomy series**: if the elements `T i j`, `i ≠ j`, are the
images of the generators `t i j` under a homomorphism `φ` from the enveloping algebra of the
Drinfeld–Kohno Lie algebra, then along every piecewise smooth path of configurations the transport
of `KZ.pathTransport` is the image under `φ` of the official `KZ.holonomySeries`. -/
theorem pathTransport_eq_map_holonomySeries
    {φ : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) →ₐ[ℂ] A}
    (hφ : ∀ (i j : Fin n) (h : i ≠ j), φ (UniversalEnvelopingAlgebra.ι ℂ (gen ℂ i j h)) = T i j)
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) :
    pathTransport T γ = PowerSeries.map φ.toRingHom (holonomySeries n (pathPoints γ)).1 := by
  set T' : Fin n → Fin n → A := fun i j => φ (UniversalEnvelopingAlgebra.ι ℂ (genFamily ℂ i j))
  have hT' : ∀ i j, i ≠ j → T i j = T' i j := fun i j h => by
    simp only [T', genFamily_of_ne ℂ h, hφ]
  have hflat' := isAlgFlat_of_algHom (T := T') (φ := φ) fun i j h => by
    simp only [T', genFamily_of_ne ℂ h]
  have hc := isCurve_pathPoints γ hγ
  rw [pathTransport_congr_offDiag (isAlgFlat_of_algHom hφ) hflat' hT' γ hc]
  refine PowerSeries.ext fun k => ?_
  rw [coeff_pathTransport_eq_sum hflat' (fun i => by simp [T', genFamily])
    (fun i j => by simp only [T', genFamily_comm ℂ i j]) γ hc k, PowerSeries.coeff_map,
    holonomySeries, PowerSeries.coeff_mk, seriesTerm]
  refine Eq.trans ?_ (map_sum φ _ _).symm
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, iteratedIntegral_pullbackCoeff, map_list_prod, List.map_ofFn]
  refine congrArg (fun l : List A => _ • l.prod) (congrArg List.ofFn (funext fun i => ?_))
  simp only [T', genFamily_of_ne ℂ (w i).2.ne]
  rfl

/-- **The two holonomies agree**: along every piecewise smooth path of configurations the transport
with the generators `t i j` as coefficients is the official holonomy series. -/
theorem pathTransport_gen {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) :
    pathTransport (fun i j => UniversalEnvelopingAlgebra.ι ℂ (genFamily ℂ i j)) γ =
      (holonomySeries n (pathPoints γ)).1 :=
  (pathTransport_eq_map_holonomySeries (φ := AlgHom.id ℂ _)
    (fun i j h => by rw [genFamily_of_ne ℂ h]; rfl) γ hγ).trans
      (PowerSeries.ext fun k => by rw [PowerSeries.coeff_map]; rfl)

end Published2.Links.KZ
