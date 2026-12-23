/-
Maps of space into a three-manifold made of a curve and two flows.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Frame
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.LeafLoop

/-!
# Maps made of a curve and two flows

From a curve, the flow of a field, and then the flow of a second field one makes a map of space.
Its derivative on the first axis is given by the velocity of the curve and the two fields.

## Main definitions

* `FurtherProofs.TautFoliation.tubeMap Ψ Ξ f γ`: the map, for the flow `Ξ` followed by the flow
  `Ψ`, which starts at a time given by the function `f`.

## Main results

* `FurtherProofs.TautFoliation.preservesAt_tubeMap_iff`: when it preserves orientation.
-/

open Filter Manifold Module Set
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*}

/-- The map of space made of a curve and two flows. -/
def tubeMap (Ψ Ξ : ℝ → M → M) (f : M → ℝ) (γ : ℝ → M) (z : Space3) : M :=
  Ψ (z 2 + f (Ξ (z 1) (γ (z 0)))) (Ξ (z 1) (γ (z 0)))

/-- The map made of a closed curve and two flows has the period of the curve. -/
theorem tubeMap_add {Ψ Ξ : ℝ → M → M} {f : M → ℝ} {γ : ℝ → M} (hγ : Function.Periodic γ 1) (n : ℤ)
    (z : Space3) : tubeMap Ψ Ξ f γ (z + !₂[(n : ℝ), 0, 0]) = tubeMap Ψ Ξ f γ z := by
  have h := hγ.zsmul n (z 0)
  rw [zsmul_one] at h
  simp [tubeMap, h]

/-- The derivative of a curve in space is taken in the coordinates. -/
theorem hasDerivAt_space {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun r => (!₂[a r, b r, c r] : Space3)) !₂[a', b', c'] t := by
  have h : HasDerivAt (fun r => ![a r, b r, c r]) ![a', b', c'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

variable [TopologicalSpace M] [ChartedSpace Space3 M]

/-- The derivative of a map of space in the direction of a curve is the velocity of the image. -/
theorem mfderiv_apply_of_comp {f : Space3 → M} {l : ℝ → Space3} {t : ℝ} {v : Space3}
    (hl : HasDerivAt l v t) (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (l t)) {c : ℝ → M}
    {L : ℝ →L[ℝ] Space3} (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) c t L) (h : ∀ r, f (l r) = c r) :
    mfderiv (𝓡 3) (𝓡 3) f (l t) v = L 1 := by
  obtain rfl : f ∘ l = c := funext h
  have h1 := hasMFDerivAt_unique hc (hf.hasMFDerivAt.comp t hl.hasFDerivAt.hasMFDerivAt)
  refine Eq.trans ?_ (DFunLike.congr_fun h1 (1 : ℝ)).symm
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) f (l t)) (one_smul ℝ v).symm

variable {Ψ Ξ : ℝ → M → M} {V Z : (x : M) → TangentSpace (𝓡 3) x} {f : M → ℝ} {γ : ℝ → M}

/-- The map made of smooth data is smooth. -/
theorem contMDiff_tubeMap
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ξ p.1 p.2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeMap Ψ Ξ f γ) := by
  have h1 (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z : Space3 => z i :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.contMDiff
  have h2 : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z : Space3 => Ξ (z 1) (γ (z 0)) :=
    hΞ.comp ((h1 1).prodMk (hγ.comp (h1 0)))
  exact hΨ.comp (((h1 2).add (hf.comp h2)).prodMk h2)

/-- The lines in the third direction are mapped to orbits of the second flow. -/
theorem mfderiv_tubeMap_two (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeMap Ψ Ξ f γ))
    (hΨ : ∀ x, IsMIntegralCurve (fun t => Ψ t x) Z) (z : Space3) :
    mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ f γ) z (EuclideanSpace.single 2 1) =
      Z (tubeMap Ψ Ξ f γ z) := by
  have h1 : HasDerivAt (fun r : ℝ => z + r • (EuclideanSpace.single 2 1 : Space3))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 2 1 : Space3)).const_add z
  have h2 := mfderiv_apply_of_comp h1 ((hX _).mdifferentiableAt (by simp))
    (((hΨ (Ξ (z 1) (γ (z 0)))).comp_add (z 2 + f (Ξ (z 1) (γ (z 0))))) 0) fun r => by
      simp [tubeMap]
      ring_nf
  have h3 : ∀ z' : Space3, z' = z → ∀ w : Space3,
      mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ f γ) z' (EuclideanSpace.single 2 1) = w →
        mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ f γ) z (EuclideanSpace.single 2 1) = w := by
    rintro _ rfl w h
    exact h
  refine (h3 _ (by simp) _ h2).trans ((one_smul ℝ _).trans ?_)
  exact congrArg (fun r => (Z (Ψ r (Ξ (z 1) (γ (z 0)))) : Space3)) (zero_add _)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}

/-- The map preserves orientation on the axis when the velocity of the curve and the two fields are
a positive frame. -/
theorem preservesAt_tubeMap_iff
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ξ p.1 p.2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hΨZ : ∀ x, IsMIntegralCurve (fun t => Ψ t x) Z) (hΨ0 : ∀ x, Ψ 0 x = x)
    (hΞV : ∀ x, IsMIntegralCurve (fun t => Ξ t x) V) (hΞ0 : ∀ x, Ξ 0 x = x)
    (hf0 : ∀ t, f (γ t) = 0) (hΩ : ∀ x, IsPositiveAt o Ω x) (t : ℝ) :
    (Manifold.Orientation.euclidean 3).PreservesAt o (tubeMap Ψ Ξ f γ) !₂[t, 0, 0] ↔
      0 < Ω (γ t) ![curveVelocity γ t, V (γ t), Z (γ t)] := by
  have hX := contMDiff_tubeMap hΨ hΞ hf hγ
  have hY := contMDiff_tubeMap hΨ hΞ (f := fun _ => 0) contMDiff_const hγ
  have h0 : tubeMap Ψ Ξ f γ !₂[t, 0, 0] = γ t := by simp [tubeMap, hΨ0, hΞ0, hf0]
  have h0' : tubeMap Ψ Ξ (fun _ => 0) γ !₂[t, 0, 0] = γ t := by simp [tubeMap, hΨ0, hΞ0]
  let D : Space3 →L[ℝ] Space3 := mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ f γ) !₂[t, 0, 0]
  let D' : Space3 →L[ℝ] Space3 := mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ (fun _ => 0) γ) !₂[t, 0, 0]
  obtain ⟨v, hv⟩ : ∃ v : Space3, v = V (γ t) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Space3, w = Z (γ t) := ⟨_, rfl⟩
  have hD0 : D (!₂[1, 0, 0] : Space3) = curveVelocity γ t :=
    mfderiv_apply_of_comp (hasDerivAt_space (hasDerivAt_id t) (hasDerivAt_const t 0)
      (hasDerivAt_const t 0)) ((hX _).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp)).hasMFDerivAt fun r => by simp [tubeMap, hΨ0, hΞ0, hf0]
  have hD1' : D' (!₂[0, 1, 0] : Space3) = v :=
    (mfderiv_apply_of_comp (hasDerivAt_space (hasDerivAt_const 0 t) (hasDerivAt_id (0 : ℝ))
      (hasDerivAt_const 0 0)) ((hY _).mdifferentiableAt (by simp)) (hΞV (γ t) 0) fun r => by
        simp [tubeMap, hΨ0]).trans ((one_smul ℝ _).trans
          ((congrArg (fun x => (V x : Space3)) (hΞ0 (γ t))).trans hv.symm))
  have he : (EuclideanSpace.single 2 1 : Space3) = !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  have hD2 : D (!₂[0, 0, 1] : Space3) = w := by
    rw [← he]
    exact (mfderiv_tubeMap_two hX hΨZ _).trans
      ((congrArg (fun x => (Z x : Space3)) h0).trans hw.symm)
  have hD2' : D' (!₂[0, 0, 1] : Space3) = w := by
    rw [← he]
    exact (mfderiv_tubeMap_two hY hΨZ _).trans
      ((congrArg (fun x => (Z x : Space3)) h0').trans hw.symm)
  obtain ⟨k, hD1⟩ : ∃ k : ℝ, D (!₂[0, 1, 0] : Space3) = v + k • w := by
    have hq : Differentiable ℝ fun r => f (Ξ r (γ t)) :=
      (hf.comp (hΞ.comp (contMDiff_id.prodMk contMDiff_const))).contDiff.differentiable (by simp)
    have h1 := hasDerivAt_space (hasDerivAt_const (0 : ℝ) t) (hasDerivAt_id (0 : ℝ))
      (hasDerivAt_const (0 : ℝ) 0)
    have h2 := (((hX _).mdifferentiableAt (by simp)).hasMFDerivAt (x := !₂[t, 0, 0])).comp (0 : ℝ)
      h1.hasFDerivAt.hasMFDerivAt
    have h3 := mfderiv_apply_of_comp (hasDerivAt_space (hasDerivAt_const 0 t)
      (hasDerivAt_id (0 : ℝ)) (hq 0).hasDerivAt) ((hY _).mdifferentiableAt (by simp)) h2 fun r => by
        simp [tubeMap]
    have h4 : ∀ z : Space3, z = !₂[t, 0, 0] → ∀ v w : Space3,
        mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ (fun _ => 0) γ) z v = w → D' v = w := by
      rintro _ rfl v w h
      exact h
    have h5 := h4 _ (by simp [hΞ0, hf0]) _ _ h3
    refine ⟨deriv (fun r => f (Ξ r (γ t))) 0, Eq.trans ?_ (h5.symm.trans ?_)⟩
    · exact congrArg D (one_smul ℝ _).symm
    · rw [← hD1', ← hD2', ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
  have h1 : (fun i => D (EuclideanSpace.single i 1)) = ![curveVelocity γ t, v + k • w, w] := by
    rw [← hD0, ← hD1, ← hD2]
    ext i : 1
    fin_cases i <;> refine congrArg D ?_ <;> ext j <;> fin_cases j <;> simp
  have h2 : ∀ x, x = γ t → ∀ w : Fin 3 → Space3, Ω x w = Ω (γ t) w := by
    rintro _ rfl w
    rfl
  have h3 : Ω (tubeMap Ψ Ξ f γ !₂[t, 0, 0]) (fun i => D (EuclideanSpace.single i 1)) =
      Ω (γ t) ![curveVelocity γ t, v, w] := by
    refine (h2 _ h0 _).trans ?_
    rw [h1]
    exact threeForm_add_smul (Ω (γ t)) _ _ _ _
  rw [preservesAt_euclidean_iff (hΩ _), ← hv, ← hw, ← h3]
  exact Iff.rfl

/-- On a closed manifold a smooth field has a smooth flow. -/
theorem exists_flow [T2Space M] [CompactSpace M] 
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ Ξ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ξ p.1 p.2) ∧
      (∀ x, Ξ 0 x = x) ∧ ∀ x, IsMIntegralCurve (fun t => Ξ t x) V := by
  obtain ⟨Ξ, h1, h2, h3, -⟩ := Manifold.exists_contMDiff_flow hV isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint' x) fun x hx => (hx (mem_univ x)).elim
  exact ⟨Ξ, h1, h2, h3⟩

end FurtherProofs.TautFoliation
