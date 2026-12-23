/-
Good circle tubes made thinner.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodNull

/-!
# Good circle tubes made thinner

A circle tube given near the circle only is pushed into small neighbourhoods of the circle.  The
thin tubes which arise are good or not at the same time, as the normal vectors along them are
multiples of each other.

## Main results

* `HandleCalculus.Wall.IsCircleTube.isGoodNull_thinCircle_iff`: two thin tubes.
-/

open Set Function Filter Topology Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {T T' : CircleModel → Z.carrier}

/-- A vector at a point of the core with its normal part multiplied. -/
private def stretch (x : ℝ × TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel) :
    TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel :=
  ⟨((0 : EuclideanSpace ℝ (Fin 3)), x.2.proj.2),
    (x.1 • (x.2.2.1 : EuclideanSpace ℝ (Fin 3)), x.2.2.2)⟩

/-- It depends continuously on the factor and the vector. -/
private theorem continuous_stretch : Continuous stretch := by
  have hp : Continuous (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1)
      Circle).symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have hq : Continuous (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1) Circle) :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous
  let e := tangentBundleModelSpaceHomeomorph (𝓡 3)
  have h1 : Continuous fun x : ℝ × TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel =>
      e.symm (((0 : EuclideanSpace ℝ (Fin 3))),
        x.1 • (e (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1) Circle x.2).1).2) :=
    e.symm.continuous.comp (continuous_const.prodMk (continuous_fst.smul
      (continuous_snd.comp (e.continuous.comp (continuous_fst.comp (hq.comp continuous_snd))))))
  exact (hp.comp (h1.prodMk (continuous_snd.comp (hq.comp continuous_snd)))).congr fun x => rfl

/-- The differential of a thin tube at the core is that of the tube on the stretched vectors. -/
private theorem tangentMap_thinCircle {r : ℝ}
    (hT : ∀ θ : Circle, MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T ((0, θ) : CircleModel))
    {x : TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel} (hx : x.proj.1 = 0) :
    tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (thinCircle r T) x =
      tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T (stretch (r, x)) := by
  obtain ⟨⟨v, θ⟩, u⟩ := x
  obtain rfl : v = 0 := hx
  have h := HasMFDerivAt.prodMap (p := (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel))
    (hasFDerivAt_squash_zero r).hasMFDerivAt (hasMFDerivAt_id (I := 𝓡 1) θ)
  rw [(hasFDerivAt_squash_zero r).hasMFDerivAt.mfderiv, mfderiv_id] at h
  have h0 : Prod.map (squash r) id ((0, θ) : CircleModel) = ((0, θ) : CircleModel) :=
    Prod.ext (squash_zero r) rfl
  have h1 : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T
      (Prod.map (squash r) id ((0, θ) : CircleModel)) := by
    rw [h0]
    exact hT θ
  change tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (T ∘ Prod.map (squash r) id) _ = _
  rw [tangentMap_comp_at _ h1 h.mdifferentiableAt]
  refine congrArg (tangentMap _ _ T) (Bundle.TotalSpace.ext h0 (heq_of_eq ?_))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] _ => L u)
    h.mfderiv

/-- Two circle tubes are good at the same time if they have the same core and the normal vectors of
one are those of the other, multiplied by `c`. -/
private theorem isGoodNull_iff_of_stretch (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T') {c : ℝ}
    (hc : 0 < c) (h : ∀ x : TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel, x.proj.1 = 0 →
      tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T' x =
        tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T (stretch (c, x))) :
    hT'.IsGoodNull ↔ hT.IsGoodNull := by
  have hd := fun θ : Circle => hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt
    (x := ((0, θ) : CircleModel)) (by simp)
  have hpos : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) * 1 + t * c := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h hc, t.2.2]
  let G : unitInterval × Circle → ↥(framesOn Z.orientation univ) := fun x =>
    (hT.thin (hpos x.1)).frameLoop (B := univ) (fun _ => mem_univ _) x.2
  have hG1 : ∀ x i, (G x).1.1 i = tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T
      (stretch ((1 - (x.1 : ℝ)) * 1 + x.1 * c, (coreLoop x.2).1.1 i)) := fun x i =>
    tangentMap_thinCircle hd rfl
  have hG : Continuous G := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    refine ((hT.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp
      (continuous_stretch.comp ((show Continuous fun x : unitInterval × Circle =>
        (1 - (x.1 : ℝ)) * 1 + x.1 * c by fun_prop).prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (coreLoop.continuous.comp continuous_snd))))))).congr fun x => ?_
    exact (hG1 x i).symm
  have hhom : (hT.frameLoop (B := univ) fun _ => mem_univ _).Homotopic
      (hT'.frameLoop fun _ => mem_univ _) := by
    refine ⟨⟨⟨G, hG⟩, fun θ => ?_, fun θ => ?_⟩⟩
    · refine Subtype.ext (Subtype.ext (funext fun i => (hG1 _ i).trans ?_))
      refine congrArg (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T)
        (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl)))
      simp [stretch]
    · refine Subtype.ext (Subtype.ext (funext fun i => (hG1 _ i).trans ?_))
      rw [show (1 - ((1 : unitInterval) : ℝ)) * 1 + ((1 : unitInterval) : ℝ) * c = c by simp]
      exact (h _ rfl).symm
  have hcore : hT'.coreMap = hT.coreMap := ContinuousMap.ext fun θ =>
    congrArg Bundle.TotalSpace.proj (h ⟨((0, θ) : CircleModel), 0⟩ rfl)
  have h3 : ∀ {X : Type} [TopologicalSpace X] {γ δ : C(Circle, X)}, γ.Homotopic δ →
      (δ.Nullhomotopic ↔ γ.Nullhomotopic) := fun h =>
    ⟨fun ⟨x, hx⟩ => ⟨x, h.trans hx⟩, fun ⟨x, hx⟩ => ⟨x, h.symm.trans hx⟩⟩
  rw [IsCircleTube.IsGoodNull, IsCircleTube.IsGoodNull, hcore]
  exact and_congr_right' (not_congr (h3 ((ContinuousMap.Homotopic.refl _).comp hhom)))

/-- **Two thin tubes** which arise from one tube near a circle are good at the same time. -/
theorem IsCircleTube.isGoodNull_thinCircle_iff {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : IsCircleTube Z (thinCircle r T)) (h' : IsCircleTube Z (thinCircle r' T)) :
    h'.IsGoodNull ↔ h.IsGoodNull := by
  have hd : ∀ θ : Circle, MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T
      ((0, θ) : CircleModel) := fun θ => by
    have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := T)
      ((isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr 0).prodMap
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph θ))
      (h.isLocalDiffeomorph (0, θ)) (.of_forall fun _ => rfl)
    have h2 : Prod.map (squash r) (Diffeomorph.refl (𝓡 1) Circle ∞) ((0, θ) : CircleModel) =
        ((0, θ) : CircleModel) := Prod.ext (squash_zero r) rfl
    rw [h2] at h1
    exact h1.mdifferentiableAt (by simp)
  refine isGoodNull_iff_of_stretch h h' (div_pos hr' hr) fun x hx => ?_
  rw [tangentMap_thinCircle hd hx, tangentMap_thinCircle hd rfl]
  refine congrArg (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T)
    (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl)))
  simp [stretch, smul_smul, hr.ne', mul_div_cancel₀]

end HandleCalculus.Wall
