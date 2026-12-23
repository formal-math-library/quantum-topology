import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.DoubleCircles
import Canon.Lemmas.Manifold3.SlopeCurve

/-!
# Closed curves around circles of one slope

Let the components of a subset of the torus be circles of one slope.  Any two closed curves that run
around them without turning back have powers with the same class in the group of the torus.

## Main results

* `exists_zpow_circleClass_eq`
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace Published.Links.BoundarySlope

variable {M : Type*} [TopologicalSpace M] {T : C(Canon.Torus, M)} (hT : IsEmbedding T)

include hT

/-- A path on an embedded torus comes from a path of the torus. -/
theorem exists_map_eq {u v : Canon.Torus} (β : Path (T u) (T v)) (hβ : ∀ t, β t ∈ range T) :
    ∃ β' : Path u v, β'.map T.continuous = β := by
  choose γ hγ using hβ
  have hγc : Continuous γ := by
    rw [hT.continuous_iff, show T ∘ γ = β from funext hγ]
    exact β.continuous
  exact ⟨⟨⟨γ, hγc⟩, hT.injective ((hγ 0).trans β.source), hT.injective ((hγ 1).trans β.target)⟩,
    Path.ext (funext hγ)⟩

/-- Loops on an embedded torus commute. -/
theorem commute_of_forall_mem_range {x : M} {l l' : Path x x} (hl : ∀ t, l t ∈ range T)
    (hl' : ∀ t, l' t ∈ range T) : Commute (fromPath (.mk l)) (fromPath (.mk l')) := by
  obtain ⟨u, rfl⟩ : x ∈ range T := l.source ▸ hl 0
  obtain ⟨k, rfl⟩ := exists_map_eq hT l hl
  obtain ⟨k', rfl⟩ := exists_map_eq hT l' hl'
  exact (show Commute (fromPath (.mk k)) (fromPath (.mk k')) from
    mul_comm_of_isTopologicalGroup u _ _).map (FundamentalGroup.map T u)

omit hT

variable {p q : ℤ} {hpq : IsCoprime p q} {A : Set Canon.Torus}
  (hA : ∀ a ∈ A, (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy (connectedComponentIn A a))

include hA

/-- A closed curve around circles of one slope that does not turn back has a non-zero multiple of
their class. -/
theorem exists_loopClass_eq {k : C(Circle, Canon.Torus)} (hk : IsLocallyInjective k)
    (hkA : ∀ z, k z ∈ A) : ∃ d : ℤ, d ≠ 0 ∧ Torus.loopClass k = d • ![q, p] := by
  obtain ⟨c, hc, hcr, hq, hp⟩ := Knot.exists_parametrisation_of_isRepresentedBy (hA _ (hkA 1))
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hce := (c.continuous.isClosedEmbedding hc).isEmbedding
  have hmem : ∀ z, k z ∈ range c := fun z => by
    rw [hcr]
    exact (isPreconnected_range k.continuous).subset_connectedComponentIn ⟨1, rfl⟩
      (range_subset_iff.2 hkA) ⟨z, rfl⟩
  choose σ hσ using hmem
  have hσc : Continuous σ := by
    rw [hce.continuous_iff, show c ∘ σ = k from funext hσ]
    exact k.continuous
  obtain rfl : c.comp ⟨σ, hσc⟩ = k := ContinuousMap.ext hσ
  refine ⟨Circle.degree ⟨σ, hσc⟩, Circle.degree_ne_zero_of_isLocallyInjective fun z => ?_, ?_⟩
  · obtain ⟨V, hV, hzV, hVi⟩ := hk z
    exact ⟨V, hV, hzV, fun a ha b hb hab => hVi ha hb (congrArg c hab)⟩
  · have hq' := (Circle.degree_eq_of_homotopic hq.symm).trans (Circle.degree_zpow q)
    have hp' := (Circle.degree_eq_of_homotopic hp.symm).trans (Circle.degree_zpow p)
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Torus.loopClass_zero, ← ContinuousMap.comp_assoc, Circle.degree_comp, hq', mul_comm]
      rfl
    · rw [Torus.loopClass_one, ← ContinuousMap.comp_assoc, Circle.degree_comp, hp', mul_comm]
      rfl

include hT

/-- **Closed curves around circles of one slope have common powers.** -/
theorem exists_zpow_circleClass_eq {κ₀ κ₁ : C(Circle, M)} (h₀ : IsLocallyInjective κ₀)
    (h₁ : IsLocallyInjective κ₁) (hκ₀ : ∀ z, κ₀ z ∈ T '' A) (hκ₁ : ∀ z, κ₁ z ∈ T '' A)
    (β : Path (κ₀ 1) (κ₁ 1)) (hβ : ∀ t, β t ∈ range T) : ∃ a b : ℤ, a ≠ 0 ∧
      fundamentalGroupMulEquivOfPath β (circleClass κ₀) ^ a = circleClass κ₁ ^ b := by
  have hlift : ∀ κ : C(Circle, M), IsLocallyInjective κ → (∀ z, κ z ∈ T '' A) →
      ∃ k : C(Circle, Canon.Torus), T.comp k = κ ∧ (∀ z, k z ∈ A) ∧ IsLocallyInjective k := by
    intro κ hκ hκA
    choose k hkA hk using hκA
    have hkc : Continuous k := by
      rw [hT.continuous_iff, show T ∘ k = κ from funext hk]
      exact κ.continuous
    refine ⟨⟨k, hkc⟩, ContinuousMap.ext hk, hkA, fun z => ?_⟩
    obtain ⟨V, hV, hzV, hVi⟩ := hκ z
    exact ⟨V, hV, hzV, fun a ha b hb hab =>
      hVi ha hb ((hk a).symm.trans ((congrArg T hab).trans (hk b)))⟩
  obtain ⟨k₀, rfl, hk₀, h₀⟩ := hlift κ₀ h₀ hκ₀
  obtain ⟨k₁, rfl, hk₁, h₁⟩ := hlift κ₁ h₁ hκ₁
  obtain ⟨β, rfl⟩ : ∃ β' : Path (k₀ 1) (k₁ 1), β'.map T.continuous = β := exists_map_eq hT β hβ
  obtain ⟨d₀, -, hd₀⟩ := exists_loopClass_eq hA h₀ hk₀
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_loopClass_eq hA h₁ hk₁
  have key : fundamentalGroupMulEquivOfPath β (circleClass k₀) ^ d₁ = circleClass k₁ ^ d₀ := by
    refine (torusEquiv (k₁ 1).1 (k₁ 1).2).injective ?_
    have e₀ := (Torus.representsLoop_iff_torusEquiv k₀ (z := (k₁ 1).1) (w := (k₁ 1).2) _).1
      ((representsLoop_mulEquivOfPath_iff β).2 (representsLoop_circleClass k₀))
    have e₁ := (Torus.representsLoop_iff_torusEquiv k₁ (z := (k₁ 1).1) (w := (k₁ 1).2) _).1
      (representsLoop_circleClass k₁)
    rw [map_zpow, map_zpow]
    refine (congrArg (· ^ d₁) e₀).trans (Eq.trans ?_ (congrArg (· ^ d₀) e₁).symm)
    rw [hd₀, hd₁']
    simp only [Prod.pow_mk, ← ofAdd_zsmul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, mul_left_comm d₁]
  refine ⟨d₁, d₀, hd₁, ?_⟩
  have h := congrArg (FundamentalGroup.map T (k₁ 1)) key
  rw [map_zpow, map_zpow, map_fundamentalGroupMulEquivOfPath] at h
  exact h

end Published.Links.BoundarySlope
