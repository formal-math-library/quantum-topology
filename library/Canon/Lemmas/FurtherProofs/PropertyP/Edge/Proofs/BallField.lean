/-
A ball with one suture has a field without zeros across its edge.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.EdgeRates

/-!
# The field of a ball with one suture

A taut piece of the three-sphere with a sphere for its edge and one suture is the unit ball of a
chart with the suture on the equator.  A field that points upwards in the ball, leaning so that it
leaves the ball where the sign is positive, makes the height of the chart increase everywhere.

## Main results

* `FurtherProofs.PropertyP.exists_ballField`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open Canon Canon.Sutured
open scoped Manifold ContDiff RealInnerProductSpace
open private up inner_up exists_chart_equator chart_data exists_weight fderiv_up_pos from
  Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball

namespace FurtherProofs.PropertyP

/-- **The field of a ball.** A taut piece of the three-sphere with a sphere for its edge and
connected sutures has a field across its edge and a function with the signs of the sutures on the
edge that increases along the field in the whole piece. -/
theorem exists_ballField {P : Piece SphereThree} (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) :
    ∃ (X : SphereThree → EuclideanSpace ℝ (Fin 3)) (f : SphereThree → ℝ),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ CrossesEdge X P.height P.sign ∧
      (∀ x, 0 ≤ P.height x → 0 < rateAlong X f x) ∧
      ∀ x, P.height x = 0 → (0 < P.sign x ↔ 0 < f x) ∧ (P.sign x = 0 ↔ f x = 0) := by
  obtain ⟨φ, hφ, hφ', htg, hside, hedge, hsign⟩ := exists_chart_equator P ht he hs
  obtain ⟨g, S, hg, hS, hgc, hSc, hg1, hg0, hrad, htr⟩ := chart_data hφ hφ' htg hside hedge
  simp only [← hS] at hsign
  obtain ⟨μ, hμ, hup⟩ := exists_weight hSc.continuous hsign
  set v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => up + (μ * S y - y 2) • y
  have hvc : ContDiff ℝ ∞ v := contDiff_const.add
    (((contDiff_const.mul hSc).sub (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).smul contDiff_id)
  have hv2 : ∀ y, v y 2 = 1 + (μ * S y - y 2) * y 2 := fun y => by simp [v, up]
  obtain ⟨V, hV, hVd⟩ :=
    exists_chartField (φ.mem_maximalAtlas_of_contMDiffOn hφ hφ') hvc
  have hK : P.side ⊆ φ.source := by
    rw [hside]
    rintro _ ⟨y, -, rfl⟩
    exact φ.map_target (htg ▸ mem_univ y)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    φ.open_source.isClosed_compl (P.isCompactSide.isCompact.isClosed : IsClosed P.side)
    (disjoint_left.2 fun x hx hx' => hx (hK hx'))
  have hy : ∀ x, 0 ≤ P.height x → ‖φ x‖ ≤ 1 := fun x hx => (hg1 _).1 (by
    rw [hg, φ.left_inv (hK hx)]; exact hx)
  have hy1 : ∀ x, P.height x = 0 → ‖φ x‖ = 1 := fun x hx => (hg0 _).1 (by
    rw [hg, φ.left_inv (hK hx.ge)]; exact hx)
  set X : SphereThree → EuclideanSpace ℝ (Fin 3) := fun x => χ x • (V x : EuclideanSpace ℝ (Fin 3))
  set f : SphereThree → ℝ := fun x => χ x * φ x 2
  have hzero : ∀ {x}, x ∉ φ.source → ∀ᶠ y in 𝓝 x, χ y = 0 := fun hx =>
    hχ0.filter_mono (nhds_le_nhdsSet hx)
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree) := fun x => by
    by_cases hx : x ∈ φ.source
    · exact χ.contMDiff.contMDiffAt.smul_section
        (hV.contMDiffAt (φ.open_source.mem_nhds hx))
    · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) x).congr_of_eventuallyEq ?_
      filter_upwards [hzero hx] with y hy'
      simp [X, hy', Bundle.zeroSection]
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    by_cases hx : x ∈ φ.source
    · have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff
      exact χ.contMDiff.contMDiffAt.mul
        ((hz.comp_contMDiffOn hφ).contMDiffAt (φ.open_source.mem_nhds hx))
    · refine contMDiffAt_const.congr_of_eventuallyEq (?_ : f =ᶠ[𝓝 x] fun _ => 0)
      filter_upwards [hzero hx] with y hy'
      simp [f, hy']
  have hone : ∀ {x}, 0 ≤ P.height x → χ x = 1 := fun hx => hχ1.self_of_nhdsSet _ hx
  -- the derivatives along the field, in the chart
  have hrate : ∀ (u : SphereThree → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x, 0 ≤ P.height x →
      rateAlong X u x = fderiv ℝ (u ∘ φ.symm) (φ x) (v (φ x)) := fun u hu x hx => by
    rw [← (hVd x (hK hx)).2 u (hu.mdifferentiableAt (by simp))]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x (χ x • (V x : EuclideanSpace ℝ (Fin 3))) = _
    rw [hone hx, one_smul]
    rfl
  have hratef : ∀ x, 0 ≤ P.height x → rateAlong X f x = v (φ x) 2 := fun x hx => by
    rw [hrate f hf x hx]
    have hev : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun y => y 2 := by
      have h1 : ∀ᶠ y in 𝓝 (φ x), χ (φ.symm y) = 1 :=
        (φ.continuousAt_symm (htg ▸ mem_univ _)).tendsto.eventually
          (by rw [φ.left_inv (hK hx)]; exact hχ1.filter_mono (nhds_le_nhdsSet (s := P.side) hx))
      filter_upwards [h1] with y hy'
      simp [f, hy', φ.right_inv (htg ▸ mem_univ y)]
    rw [hev.fderiv_eq]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (v (φ x)))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  have hposf : ∀ x, 0 ≤ P.height x → 0 < rateAlong X f x := fun x hx => by
    rw [hratef x hx, hv2]
    exact hup _ (hy x hx)
  -- the coefficient at the edge
  have hc : Continuous fun x => χ x * (-μ * fderiv ℝ g (φ x) (φ x)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ φ.source
    · exact χ.contMDiff.continuous.continuousAt.mul (continuousAt_const.mul
        ((((hgc.continuous_fderiv (by simp)).clm_apply continuous_id).continuousAt).comp
          (φ.continuousAt hx)))
    · refine continuousAt_const.congr (?_ : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] _)
      filter_upwards [hzero hx] with y hy'
      simp [hy']
  refine ⟨X, f, hX, hf, ⟨⟨_, hc, fun x hx => ?_⟩, fun x hx hx0 => ?_⟩, hposf, fun x hx => ?_⟩
  · obtain ⟨hlin, hneg⟩ := hrad _ (hy1 x hx)
    refine ⟨?_, ?_⟩
    · rw [hone hx.ge, one_mul]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hμ) hneg
    rw [hrate _ P.isCompactSide.contMDiff x hx.ge,
      show P.height ∘ φ.symm = g from (funext hg).symm, hlin, hone hx.ge,
      show P.sign x = S (φ x) by rw [hS, φ.left_inv (hK hx.ge)]]
    have hi : ⟪φ x, v (φ x)⟫ = μ * S (φ x) := by
      simp only [v, inner_add_right, inner_smul_right, inner_up, real_inner_self_eq_norm_sq,
        hy1 x hx]
      ring
    rw [hi]
    ring
  · have hn := hy1 x hx
    have hS0 : S (φ x) = 0 := by rw [hS, φ.left_inv (hK hx.ge)]; exact hx0
    have h2 := ((hsign _ hn).2).1 hS0
    rw [hrate _ P.contMDiff_sign x hx.ge, show P.sign ∘ φ.symm = S from (funext hS).symm,
      show v (φ x) = up by simp [v, hS0, h2]]
    exact fderiv_up_pos (hSc.differentiable (by simp)) hsign hn h2 (htr _ hn hS0)
  · rw [show f x = φ x 2 by simp [f, hone hx.ge],
      show P.sign x = S (φ x) by rw [hS, φ.left_inv (hK hx.ge)]]
    exact hsign _ (hy1 x hx)

end FurtherProofs.PropertyP

end
