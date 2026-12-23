/-
The cup pairing of a solid torus in terms of the periods of closed one-cochains.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.FloerTheory.CobordismDegree.SurfacePeriods
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.SingularCohomology.One

/-!
# Periods on a solid torus

On the open solid torus `S¹ × ℂ`, let `ψ` be a rational one-cocycle, and let `Γ` be a rational
one-cochain which is closed off the closed solid torus `S¹ × D`.  Up to a constant which does not
depend on the two, the cup pairing of `ψ` with the coboundary of `Γ` is the product of the value of
`ψ` on the core with the value of `Γ` on a meridian.

## Main definitions

* `FloerTheory.CobordismDegree.tubeCore`, `FloerTheory.CobordismDegree.tubeMeridian`: the core and the
  meridians.

## Main results

* `FloerTheory.CobordismDegree.map_circleLoop_of_homotopy`: freely homotopic curves.
* `FloerTheory.CobordismDegree.exists_mul_eq_cupPairing`: the pairing of the solid torus.
-/

open Set Metric AlgebraicTopology SingularCochain SingularSimplex FundamentalGroup
open CategoryTheory Simplicial Opposite

noncomputable section

namespace FloerTheory.CobordismDegree

section Loops

variable {X : Type} [TopologicalSpace X]

/-- A closed one-cochain on the whole space satisfies the cocycle condition. -/
theorem mem_oneCocycles_of_mem_cocyclesOn {ψ : singularCochain X ℚ 1}
    (hψ : ψ ∈ cocyclesOn univ 1) : ψ ∈ oneCocycles X ℚ := by
  rw [cocyclesOn_univ] at hψ
  exact (mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ X ℚ).le hψ)

/-- Freely homotopic curves have the same value under a closed one-cochain. -/
theorem map_circleLoop_of_homotopic {A : Type*} [AddCommGroup A] (φ : oneCocycles X A)
    {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    φ.1 (ofPath (circleLoop γ)) = φ.1 (ofPath (circleLoop γ')) := by
  rw [map_circleLoop φ (representsLoop_circleClass γ),
    map_circleLoop φ ((representsLoop_circleClass γ).of_homotopic h)]

/-- The value of a closed one-cochain changes sign on a curve run backwards. -/
theorem map_circleLoop_of_inv {A : Type*} [AddCommGroup A] (φ : oneCocycles X A)
    {γ γ' : C(Circle, X)} (h : ∀ z, γ' z = γ z⁻¹) :
    φ.1 (ofPath (circleLoop γ')) = -φ.1 (ofPath (circleLoop γ)) := by
  rw [map_circleLoop φ (representsLoop_circleClass γ),
    map_circleLoop φ ((representsLoop_circleClass γ).inv h), ofMul_inv, map_neg]

/-- The value of a pulled back cochain on a closed curve is the value on the image curve. -/
theorem singularCochainMap_circleLoop {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (ψ : singularCochain X ℚ 1) (γ : C(Circle, Y)) :
    singularCochainMap ℚ ℚ 1 f ψ (ofPath (circleLoop γ)) =
      ψ (ofPath (circleLoop (f.comp γ))) := by
  rw [singularCochainMap_apply, toSSet_map_ofPath]
  rfl

/-- Curves which are freely homotopic in a set have the same value under a one-cochain which is
closed on the set. -/
theorem map_circleLoop_of_homotopy {W : Set X} {ψ : singularCochain X ℚ 1}
    (hψ : ψ ∈ cocyclesOn W 1) {γ γ' : C(Circle, X)} (F : γ.Homotopy γ') (hF : ∀ p, F p ∈ W) :
    ψ (ofPath (circleLoop γ)) = ψ (ofPath (circleLoop γ')) := by
  have h := singularCochainMap_mem_cocyclesOn F.toContinuousMap hψ
  rw [show F.toContinuousMap ⁻¹' W = univ from eq_univ_of_forall hF] at h
  let i : unitInterval → C(Circle, unitInterval × Circle) := fun s => ⟨fun u => (s, u), by fun_prop⟩
  have hi : (i 0).Homotopic (i 1) := ⟨⟨⟨fun p => p, by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have h1 := map_circleLoop_of_homotopic ⟨_, mem_oneCocycles_of_mem_cocyclesOn h⟩ hi
  dsimp only at h1
  rw [singularCochainMap_circleLoop, singularCochainMap_circleLoop] at h1
  have e0 : F.toContinuousMap.comp (i 0) = γ := ContinuousMap.ext fun u => F.apply_zero u
  have e1 : F.toContinuousMap.comp (i 1) = γ' := ContinuousMap.ext fun u => F.apply_one u
  rwa [e0, e1] at h1

/-- A closed one-cochain on a subset is the restriction of a one-cochain of the space. -/
theorem exists_cochain_extension {W : Set X} (g : oneCocycles ↥W ℚ) :
    ∃ G ∈ cocyclesOn W 1, singularCochainMap ℚ ℚ 1 ((ContinuousMap.id X).restrict W) G = g.1 := by
  obtain ⟨G, hG⟩ := LinearMap.funLeft_surjective_of_injective ℚ ℚ _
    (singularSimplexMap_injective 1 (f := (ContinuousMap.id X).restrict W)
      Subtype.val_injective) g.1
  refine ⟨G, (singularCochainMap_restrict_eq_zero_iff ℚ).1 ?_, hG⟩
  rw [singularCochainMap_singularCoboundary]
  refine (congrArg _ hG).trans (mem_singularCocycles_iff.1 ?_)
  rw [singularCocycles_one_eq, mem_oneCocyclesSubmodule]
  exact g.2

end Loops

/-- The core of the solid torus. -/
def tubeCore : C(Circle, Circle × ℂ) := ⟨fun u => (u, 0), by fun_prop⟩

/-- The meridian of radius `r`. -/
def tubeMeridian (r : ℝ) : C(Circle, Circle × ℂ) := ⟨fun u => (1, r * u), by fun_prop⟩

/-- A closed one-cochain on the solid torus which vanishes on the core is a coboundary. -/
theorem mem_coboundariesOn_of_tubeCore {ψ : singularCochain (Circle × ℂ) ℚ 1}
    (hψ : ψ ∈ cocyclesOn univ 1) (h : ψ (ofPath (circleLoop tubeCore)) = 0) :
    ψ ∈ coboundariesOn univ 1 := by
  let e : ContinuousMap.HomotopyEquiv (Circle × ℂ) Circle :=
    { toFun := ⟨Prod.fst, continuous_fst⟩
      invFun := tubeCore
      left_inv := ⟨⟨⟨fun p => (p.2.1, ((p.1 : ℝ) : ℂ) * p.2.2), by fun_prop⟩,
        fun p => by simp [tubeCore], fun p => by simp⟩⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  let φ : oneCocycles (Circle × ℂ) ℚ := ⟨ψ, mem_oneCocycles_of_mem_cocyclesOn hψ⟩
  have h0 : loopHom (tubeCore 1) φ = 0 := AddMonoidHom.ext fun p => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (forall_mem_zpowers_of_homotopyEquiv_circle e
      (circleLoop tubeCore) ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => rfl) (by simp)
      p.toMul)
    rw [show p = k • Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (circleLoop tubeCore)))
      from hk.symm, map_zsmul, loopHom_apply]
    exact (congrArg (k • ·) h).trans (smul_zero k)
  obtain ⟨β, hβ⟩ : ψ ∈ singularCoboundariesB ℚ (Circle × ℂ) ℚ 1 := by
    rw [singularCoboundaries_one_eq, mem_oneCoboundariesSubmodule]
    exact mem_oneCoboundaries_of_loopHom_eq_zero _ φ h0
  exact hβ ▸ singularCoboundary_mem_coboundariesOn univ β

/-- **The pairing of the solid torus.**  Up to a constant, the cup pairing of a closed one-cochain
with the coboundary of a one-cochain which is closed off the closed solid torus of radius one is the
value of the first on the core times the value of the second on a meridian. -/
theorem exists_mul_eq_cupPairing {O : singularChain (Circle × ℂ) 3 → Circle × ℂ → Prop}
    (hO : IsOrientation O) : ∃ c : ℚ, ∀ ψ ∈ cocyclesOn univ 1,
      ∀ Γ ∈ cocyclesOn ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)ᶜ 1,
        ψ (ofPath (circleLoop tubeCore)) * Γ (ofPath (circleLoop (tubeMeridian 2))) =
          c * Oriented.cupPairing O univ ψ (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) := by
  have hC : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  have hδ : ∀ Γ ∈ cocyclesOn ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)ᶜ 1,
      singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ ∈ compactSupportCocycles univ 2 := fun Γ hΓ =>
    mem_compactSupportCocycles.2
      ⟨⟨_, hC, subset_univ _, hΓ⟩, singularCoboundary_singularCoboundary 1 Γ⟩
  -- a cochain whose coboundary pairs to zero with all closed cochains vanishes on the meridian
  have hmer : ∀ Γ ∈ cocyclesOn ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)ᶜ 1,
      (∀ ψ ∈ cocyclesOn univ 1,
        Oriented.cupPairing O univ ψ (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) = 0) →
      Γ (ofPath (circleLoop (tubeMeridian 2))) = 0 := fun Γ hΓ h0 => by
    obtain ⟨η, ⟨K, hK, -, hηK⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1
      (Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by decide) isOpen_univ
        (show 1 + 2 = 3 from rfl) (hδ Γ hΓ) h0)
    obtain ⟨r, hr, hKr⟩ := (hK.image continuous_snd).isBounded.subset_ball_lt 2 0
    have hχ : Γ - η ∈ cocyclesOn univ 1 := by
      rw [mem_cocyclesOn, map_sub, hη, sub_self]
      exact isVanishingOn_zero _ _
    have h1 : (Γ - η) (ofPath (circleLoop (tubeMeridian r))) = 0 := by
      rw [map_circleLoop_of_homotopy hχ (γ' := ContinuousMap.const Circle (1, 0))
        ⟨⟨fun p => (1, (1 - (p.1 : ℝ) : ℂ) * r * p.2), by fun_prop⟩,
          fun u => by simp [tubeMeridian],
          fun u => by simp⟩ fun _ => mem_univ _]
      exact (map_circleLoop ⟨_, mem_oneCocycles_of_mem_cocyclesOn hχ⟩
        ((representsLoop_const_iff (1, 0)).2 ⟨Joined.refl _, rfl⟩)).trans (map_zero _)
    have h2 : η (ofPath (circleLoop (tubeMeridian r))) = 0 := hηK _ fun t ht => by
      rw [toMap_ofPath] at ht
      have h : ‖(r : ℂ) * (Circle.exp (2 * Real.pi * t 1) : ℂ)‖ < r :=
        mem_ball_zero_iff.1 (hKr ⟨_, ht, rfl⟩)
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at h
      exact (le_abs_self r).not_gt h
    have h3 : Γ (ofPath (circleLoop (tubeMeridian r))) = 0 := by
      rw [Pi.sub_apply, h2, sub_zero] at h1
      exact h1
    rw [← h3]
    refine map_circleLoop_of_homotopy hΓ
      ⟨⟨fun p => (1, ((1 - (p.1 : ℝ)) * 2 + p.1 * r : ℝ) * p.2), by fun_prop⟩,
        fun u => by simp [tubeMeridian], fun u => by simp [tubeMeridian]⟩ fun p hp => ?_
    have h : ‖(((1 - (p.1 : ℝ)) * 2 + p.1 * r : ℝ) : ℂ) * (p.2 : ℂ)‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 hp.2
    have hp1 : 1 < (1 - (p.1 : ℝ)) * 2 + p.1 * r := by nlinarith [p.1.2.1, p.1.2.2]
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at h
    exact hp1.not_ge ((le_abs_self _).trans h)
  by_cases hP : ∃ ψ ∈ cocyclesOn univ 1,
      ∃ Γ ∈ cocyclesOn ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)ᶜ 1,
        Oriented.cupPairing O univ ψ (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) ≠ 0
  · obtain ⟨ψ₁, hψ₁, Γ₁, hΓ₁, h1⟩ := hP
    have hv : ψ₁ (ofPath (circleLoop tubeCore)) ≠ 0 := fun hv =>
      h1 (Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ rfl
        (mem_coboundariesOn_of_tubeCore hψ₁ hv) (hδ Γ₁ hΓ₁))
    set v := ψ₁ (ofPath (circleLoop tubeCore))
    -- all closed cochains are multiples of the first up to coboundaries
    have hl : ∀ ψ ∈ cocyclesOn univ 1,
        ∀ Γ ∈ cocyclesOn ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)ᶜ 1,
        Oriented.cupPairing O univ ψ (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) =
          ψ (ofPath (circleLoop tubeCore)) / v *
            Oriented.cupPairing O univ ψ₁ (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) :=
      fun ψ hψ Γ hΓ => by
        have h := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ rfl
          (mem_coboundariesOn_of_tubeCore
            (sub_mem hψ (Submodule.smul_mem _ (ψ (ofPath (circleLoop tubeCore)) / v) hψ₁))
            (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]))
          (hδ Γ hΓ)
        rw [Oriented.cupPairing_sub_left hO isOpen_univ rfl hψ (Submodule.smul_mem _ _ hψ₁)
            (hδ Γ hΓ),
          Oriented.cupPairing_smul_left hO isOpen_univ rfl _ hψ₁ (hδ Γ hΓ), sub_eq_zero] at h
        exact h
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing hO isOpen_univ
      (show 1 + 2 = 3 from rfl) hψ₁
    rw [← hF _ (hδ Γ₁ hΓ₁)] at h1
    refine ⟨v * Γ₁ (ofPath (circleLoop (tubeMeridian 2))) /
      F (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ₁), fun ψ hψ Γ hΓ => ?_⟩
    have hΓ' := sub_mem hΓ (Submodule.smul_mem _ (F (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ) /
      F (singularCoboundary ℚ (Circle × ℂ) ℚ 1 Γ₁)) hΓ₁)
    have h2 := hmer _ hΓ' fun ψ' hψ' => by
      rw [hl ψ' hψ' _ hΓ', ← hF _ (hδ _ hΓ'), map_sub, map_smul, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ h1, sub_self, mul_zero]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h2
    rw [hl ψ hψ Γ hΓ, ← hF _ (hδ Γ hΓ), h2]
    field_simp
  · push Not at hP
    exact ⟨0, fun ψ _ Γ hΓ => by rw [hmer Γ hΓ fun ψ hψ => hP ψ hψ Γ hΓ, mul_zero, zero_mul]⟩

end FloerTheory.CobordismDegree

end
