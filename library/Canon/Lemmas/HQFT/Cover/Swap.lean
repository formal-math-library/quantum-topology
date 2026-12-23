import Canon.Lemmas.HQFT.Cover.Lifts
import Canon.Lemmas.HQFT.Loop.WindCirc

/-!
# An annulus whose homomorphism exchanges the two lifts through the double cover

The map `(θ, t) ↦ t` from the annulus `ℝ/ℤ × [0, 1]` to the circle `ℝ/ℤ` is constant on the two
boundary circles. Through the double cover `θ ↦ 2 θ` of the circle it has the lift
`(θ, t) ↦ t / 2`, the only lift with the value `0` on the circle at height `0`; on the circle at
height `1` this lift has the value `1 / 2`. So the homomorphism `coverTau` of this annulus sends
the basis vector of the constant lift `0` to the basis vector of the constant lift `1 / 2`: it
is not the identity.

## Main definitions

* `HQFT.Model.heightMap`: the map `(θ, t) ↦ t` from the annulus to the circle.
* `HQFT.Model.halfHeight`: its lift `(θ, t) ↦ t / 2` through the double cover.

## Main statements

* `HQFT.Model.coverTau_heightMap_ne`: the homomorphism of the annulus is not the identity.
-/

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus

universe w

/-- The map `(θ, t) ↦ t` from the annulus `ℝ/ℤ × [0, 1]` to the circle `ℝ/ℤ`: it is constant on
the two boundary circles, and the segment over the base point goes once around the circle. -/
def heightMap : C(Ann, Circ) := ⟨fun q => ((q.2 : ℝ) : Circ), by fun_prop⟩

theorem heightMap_bot (θ : Circ) : heightMap (θ, 0) = 0 :=
  AddCircle.coe_zero 1

theorem heightMap_top (θ : Circ) : heightMap (θ, 1) = 0 :=
  AddCircle.coe_period 1

/-- The lift `(θ, t) ↦ t / 2` of the map `(θ, t) ↦ t` through the double cover of the circle. -/
def halfHeight : Lifts (windCirc 2) heightMap :=
  ⟨⟨fun q => (((q.2 : ℝ) / 2 : ℝ) : Circ), by fun_prop⟩, fun q => by
    show (2 : ℤ) • ((((q.2 : ℝ) / 2 : ℝ) : ℝ) : Circ) = ((q.2 : ℝ) : Circ)
    rw [← AddCircle.coe_zsmul]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring⟩

theorem halfHeight_bot (θ : Circ) : halfHeight.1 (θ, 0) = 0 := by
  show ((((0 : unitInterval) : ℝ) / 2 : ℝ) : Circ) = 0
  simp

/-- A lift of the map `(θ, t) ↦ t` through the double cover of the circle that vanishes at one
point of the circle at height `0` is the lift `(θ, t) ↦ t / 2`. -/
theorem eq_halfHeight {G : Lifts (windCirc 2) heightMap} {θ : Circ} (h : G.1 (θ, 0) = 0) :
    G = halfHeight := by
  have hcov : IsCoveringMap (windCirc 2) :=
    (AddCircle.isAddQuotientCoveringMap_zsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  refine Subtype.ext (DFunLike.coe_injective (hcov.eq_of_comp_eq G.1.continuous
    halfHeight.1.continuous (funext fun q => (G.2 q).trans (halfHeight.2 q).symm) (θ, 0) ?_))
  rw [h, halfHeight_bot]

/-- For the double cover `θ ↦ 2 θ` of the circle, the homomorphism `coverTau` of the annulus with
the characteristic map `(θ, t) ↦ t`, from the circle with the constant map to itself, is not the
identity: it exchanges the two constant lifts `0` and `1 / 2`. -/
theorem coverTau_heightMap_ne (K : Type w) [CommRing K] [Nontrivial K] :
    coverTau (windCirc 2) K (annulusX heightMap (heightMap_bot 0) (heightMap_top 0)) ∘ₗ
        (coverAct (windCirc 2) K (circleToBase₀ (g := ContinuousMap.const Circ (0 : Circ))
          (hg := rfl) heightMap_bot)).toLinearMap ≠
      (coverAct (windCirc 2) K (circleToBase₁ (g := ContinuousMap.const Circ (0 : Circ))
        (hg := rfl) heightMap_top)).toLinearMap := by
  intro h
  let W : XCobordism.{0} Circ (0 : Circ) 1 :=
    annulusX heightMap (heightMap_bot 0) (heightMap_top 0)
  let M : XManifold.{0} Circ (0 : Circ) 1 := circleX (ContinuousMap.const Circ (0 : Circ)) rfl
  let c₀ : M.XHomeomorph W.xBase₀ := circleToBase₀ heightMap_bot
  let c₁ : M.XHomeomorph W.xBase₁ := circleToBase₁ heightMap_top
  -- evaluate at the basis vector of the constant lift `0` on the circle
  let a : Lifts (windCirc 2) M.charMap := ⟨ContinuousMap.const Circ 0, fun _ => smul_zero _⟩
  have h' : coverTau (windCirc 2) K W (coverAct (windCirc 2) K c₀ (Finsupp.single a 1)) =
      coverAct (windCirc 2) K c₁ (Finsupp.single a 1) :=
    LinearMap.congr_fun h (Finsupp.single a 1)
  -- the lift `(θ, t) ↦ t / 2` is the only lift on the annulus that extends it
  have hres : (halfHeight : Lifts (windCirc 2) W.charMap).res₀ = liftsCongr (windCirc 2) c₀ a :=
    Lifts.ext fun θ => halfHeight_bot θ
  have huniq : ∀ G : {G : Lifts (windCirc 2) W.charMap // G.res₀ = liftsCongr (windCirc 2) c₀ a},
      G = ⟨halfHeight, hres⟩ := fun G =>
    Subtype.ext (eq_halfHeight (θ := 0)
      (congrArg (fun b : Lifts (windCirc 2) W.xBase₀.charMap => b.1 (0 : Circ)) G.2))
  rw [coverAct_single, coverAct_single, coverTau_single, one_smul, coverTauVec,
    finsum_eq_single _ ⟨halfHeight, hres⟩ fun G hG => absurd (huniq G) hG] at h'
  have h0 := congrArg (fun b : Lifts (windCirc 2) W.xBase₁.charMap => b.1 (0 : Circ))
    (Finsupp.single_left_injective (one_ne_zero (α := K)) h')
  exact half_ne_zero h0

end HQFT.Model

end
