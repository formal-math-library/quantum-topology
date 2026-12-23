/-
Perturbations on isometric framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.BoundedFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms

/-!
# Perturbations and isometries

An isometry of framed four-manifolds carries perturbations of the equation of anti-self-duality to
perturbations.

## Main definition

* `FurtherProofs.PropertyP.IsPushedTerm he e' φ P P'`: the terms correspond.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.exists_isPushedTerm`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The image of a majorant under an isomorphism of measure spaces. -/
private def Majorant.push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (m : Majorant μ) (φ : X ≃ᵐ Y) (hφ : MeasurePreserving φ μ ν) : Majorant ν where
  toFun g y := m.toFun (g ∘ φ) (φ.symm y)
  bound := m.bound
  mono h y := m.mono (fun x => h (φ x)) _
  add_le hg hh y := m.add_le (hg.comp φ.measurable) (hh.comp φ.measurable) _
  smul c g hg := funext fun y => congrFun (m.smul c (hg.comp φ.measurable)) _
  measurable hg := (m.measurable (hg.comp φ.measurable)).comp φ.symm.measurable
  eLpNorm_le {g p} hg hp := by
    have h1 := m.eLpNorm_le (hg.comp φ.measurable) hp
    rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hφ] at h1
    refine le_of_eq_of_le ?_ h1
    exact eLpNorm_comp_measurePreserving (m.measurable (hg.comp φ.measurable)).aestronglyMeasurable
      (hφ.symm φ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {φ : M ≃ₘ^∞⟮I, I⟯ N}

section Push

variable (hφ : ∀ x i, mfderiv I I φ x (e i x) = f i (φ x)) (hG : ∀ (g : G) x, φ (g • x) = g • φ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
include hφ in
private theorem frameDeriv_comp_apply {g : N → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (i : Fin 4)
    (x : M) : frameDeriv e i (fun x => g (φ x)) x = frameDeriv f i g (φ x) :=
  (isFrameIdentification_of_diffeomorph hφ).frameDeriv_comp (mem_univ x) i
    (hg.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MeasurableSpace N] [BorelSpace N] in
include hφ in
private theorem orderSize_comp {κ : Type*} [Fintype κ] (hf : IsLocalFrameOn I E ∞ f univ) (m : ℕ)
    {g : κ → N → ℍ[ℝ]} (hg : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g i)) (x : M) :
    orderSize e m (fun i x => g i (φ x)) x = orderSize f m g (φ x) :=
  orderSize_eq_of_identification (isFrameIdentification_of_diffeomorph hφ) hf isOpen_univ
    (subset_univ _) m hg (fun _ _ _ => rfl) (mem_univ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
include hG in
private theorem isConnection_comp {κ : Type*} {A : κ → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    IsConnection I q fun i x => A i (φ x) := fun i =>
  ⟨(hA i).1.comp φ.contMDiff, fun _ => (hA i).2.1 _, fun g x =>
    (congrArg (A i) (hG g x)).trans ((hA i).2.2 g _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
include hG in
private theorem symm_smul (g : G) (y : N) : φ.symm (g • y) = g • φ.symm y := by
  obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
  rw [← hG, φ.symm_apply_apply, φ.symm_apply_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
include hφ in
private theorem gaugeTransform_comp (A : Fin 4 → N → ℍ[ℝ]) {u : N → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (k : Fin 4) (x : M) : gaugeTransform f u A k (φ x) =
      gaugeTransform e (fun x => u (φ x)) (fun k x => A k (φ x)) k x := by
  rw [gaugeTransform, gaugeTransform, frameDeriv_comp_apply hφ hu]

/-- The image of a perturbation under a diffeomorphism which preserves the frame. -/
private def Perturbation.push (P : Perturbation (I := I) e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) : Perturbation (I := I) f q :=
  have hj : ∀ {A : Fin 4 → N → ℍ[ℝ]} (m : ℕ), IsConnection I q A →
      orderSize f m A ∘ φ = orderSize e m fun k x => A k (φ x) := fun m hA =>
    funext fun x => (orderSize_comp hφ hf m (fun i => (hA i).1) x).symm
  have hj' : ∀ {h : Fin 3 → M → ℍ[ℝ]} (m : ℕ), (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h i)) → ∀ y,
      orderSize f m (fun i y => h i (φ.symm y)) y = orderSize e m h (φ.symm y) := fun m hh y =>
    orderSize_comp (φ := φ.symm) (mfderiv_symm_of_diffeomorph hφ) he m hh y
  have hd : ∀ {h : Fin 3 → M → ℍ[ℝ]} (k : Fin 4), (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h i)) → ∀ y,
      formSize (fun i => frameDeriv f k fun y => h i (φ.symm y)) y =
        formSize (fun i => frameDeriv e k (h i)) (φ.symm y) := fun k hh y =>
    Finset.sum_congr rfl fun i _ => congrArg _
      (frameDeriv_comp_apply (φ := φ.symm) (mfderiv_symm_of_diffeomorph hφ) (hh i) k y)
  { toFun := fun A i y => P.toFun (fun k x => A k (φ x)) i (φ.symm y)
    deriv := fun A a i y => P.deriv (fun k x => A k (φ x)) (fun k x => a k (φ x)) i (φ.symm y)
    majorant := P.majorant.push φ.toHomeomorph.toMeasurableEquiv
      (measurePreserving_of_diffeomorph hφ)
    bound := P.bound
    support := φ '' P.support
    contMDiff := fun i hA => (P.contMDiff i (isConnection_comp hG hA)).comp φ.symm.contMDiff
    re_eq_zero := fun i y hA => P.re_eq_zero i _ (isConnection_comp hG hA)
    isTwisted := fun i hA g y => by
      have h1 := P.isTwisted i (isConnection_comp hG hA) g (φ.symm y)
      rwa [← symm_smul hG] at h1
    eq_zero := fun {A} i y hy => P.eq_zero i fun h => hy ⟨_, h, φ.apply_symm_apply y⟩
    gaugeTransform := fun {A u} i y hA hu => by
      have hu' : (fun x => u (φ x)) ∈ gaugeGroup I q := ⟨hu.1.comp φ.contMDiff, fun x => hu.2.1 _,
        fun g x => (congrArg (fun y => u y * q g) (hG g x)).trans (hu.2.2 g _)⟩
      have h1 := P.gaugeTransform i (φ.symm y) (isConnection_comp hG hA) hu'
      rw [φ.apply_symm_apply] at h1
      refine Eq.trans ?_ h1
      congr 1
      exact funext fun k => funext fun x => gaugeTransform_comp hφ A hu.1 k x
    formSize_mul_sub_le := fun {A B g} y hA hB hg hgG => by
      have h1 := P.formSize_mul_sub_le (f := fun x => g (φ x)) (φ.symm y) (isConnection_comp hG hA)
        (isConnection_comp hG hB) (hg.comp φ.contMDiff) (fun g' x => by
          have := hgG g' (φ x)
          rwa [← hG] at this)
      simp only [frameDeriv_comp_apply hφ hg] at h1
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h1
      simp only [φ.apply_symm_apply]
    formSize_le := fun y hA => P.formSize_le _ (isConnection_comp hG hA)
    jetSize_le := fun {A} y hA => by
      have h1 := P.jetSize_le (φ.symm y) (isConnection_comp hG hA)
      rw [← Finset.sum_congr rfl fun k _ =>
        hd k (fun i => P.contMDiff i (isConnection_comp hG hA)) y] at h1
      exact h1.trans_eq (congrArg (fun u => _ + P.majorant.toFun u (φ.symm y)) (hj 1 hA).symm)
    contMDiff_deriv := fun i hA ha =>
      (P.contMDiff_deriv i (isConnection_comp hG hA) (isConnection_comp hG ha)).comp
        φ.symm.contMDiff
    deriv_add := fun hA ha hb => funext fun i => funext fun y => congrFun (congrFun (P.deriv_add
      (isConnection_comp hG hA) (isConnection_comp hG ha) (isConnection_comp hG hb)) i) _
    deriv_smul := fun c hA ha => funext fun i => funext fun y => congrFun (congrFun (P.deriv_smul c
      (isConnection_comp hG hA) (isConnection_comp hG ha)) i) _
    formSize_deriv_le := fun y hA ha =>
      P.formSize_deriv_le _ (isConnection_comp hG hA) (isConnection_comp hG ha)
    formSize_sub_le := fun y hA ha =>
      P.formSize_sub_le _ (isConnection_comp hG hA) (isConnection_comp hG ha)
    formSize_deriv_sub_le := fun y hA ha hb =>
      P.formSize_deriv_sub_le _ (isConnection_comp hG hA) (isConnection_comp hG ha)
        (isConnection_comp hG hb)
    jetSize_deriv_le := fun {A a} y hA ha => by
      have h1 := P.jetSize_deriv_le (φ.symm y) (isConnection_comp hG hA) (isConnection_comp hG ha)
      rw [← Finset.sum_congr rfl fun k _ => hd k (fun i => P.contMDiff_deriv i
        (isConnection_comp hG hA) (isConnection_comp hG ha)) y] at h1
      exact h1.trans_eq (congrArg₂ (fun u v => P.majorant.toFun u (φ.symm y) +
        P.majorant.toFun v (φ.symm y) * _) (hj 1 ha).symm (hj 1 hA).symm)
    formSize_secondDifference_le := fun y hA ha hb hc =>
      P.formSize_secondDifference_le _ (isConnection_comp hG hA) (isConnection_comp hG ha)
        (isConnection_comp hG hb) (isConnection_comp hG hc)
    exists_isCompact := fun {K} hK => by
      obtain ⟨L, hL, h1⟩ := P.exists_isCompact (hK.image φ.symm.continuous)
      refine ⟨φ '' L, hL.image φ.continuous, fun u v huv y hy => h1 (u ∘ φ) (v ∘ φ)
        (fun x hx => huv (mem_image_of_mem φ hx)) (mem_image_of_mem φ.symm hy)⟩
    eLpNorm_six_le := fun {a} ha => by
      have h1 := P.eLpNorm_six_le (isConnection_comp hG ha)
      have h2 : Measurable (jetSize f a) := measurable_orderSize hf 1 fun i => (ha i).1
      have h3 : Measurable (formSize a) := measurable_orderSize hf 0 fun i => (ha i).1
      have h4 : jetSize e (fun k x => a k (φ x)) = jetSize f a ∘ φ := (hj 1 ha).symm
      rw [h4, eLpNorm_comp_measurePreserving h2.aestronglyMeasurable
        (measurePreserving_of_diffeomorph hφ)] at h1
      refine le_of_eq_of_le ?_ h1
      exact eLpNorm_comp_measurePreserving (P.majorant.measurable
        (h3.comp φ.continuous.measurable)).aestronglyMeasurable
          ((measurePreserving_of_diffeomorph hφ).symm φ.toHomeomorph.toMeasurableEquiv)
    orderSize_le := fun m _ => by
      obtain ⟨C, hC⟩ := P.orderSize_le m he
      refine ⟨C, fun A y R hA hR h1 => ?_⟩
      refine (hj' m (fun i => P.contMDiff i (isConnection_comp hG hA)) y).trans_le
        (hC _ _ R (isConnection_comp hG hA) hR fun i h2 h3 => ?_)
      exact (congrArg (fun u => P.majorant.toFun u (φ.symm y)) (hj i hA).symm).trans_le (h1 i h2 h3)
    orderSize_deriv_le := fun m _ => by
      obtain ⟨C, hC⟩ := P.orderSize_deriv_le m he
      refine ⟨C, fun A a y R B hA ha hR h1 h1' => ?_⟩
      refine (hj' m (fun i => P.contMDiff_deriv i (isConnection_comp hG hA)
        (isConnection_comp hG ha)) y).trans_le (hC _ _ _ R B (isConnection_comp hG hA)
          (isConnection_comp hG ha) hR (fun i h2 h3 => ?_) fun i h2 => ?_)
      · exact (congrArg (fun u => P.majorant.toFun u (φ.symm y)) (hj i hA).symm).trans_le
          (h1 i h2 h3)
      · exact (congrArg (fun u => P.majorant.toFun u (φ.symm y)) (hj i ha).symm).trans_le
          (h1' i h2) }

end Push

variable {e' : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The isometry `φ` carries the terms of the perturbation `P` to those of `P'`. -/
structure IsPushedTerm (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 4 → (x : M) → TangentSpace I x) (φ : M ≃ₘ^∞⟮I, I⟯ N)
    (P : Perturbation (I := I) e q) (P' : Perturbation (I := I) f q) : Prop where
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M) : IsConnection I q A →
    P'.toFun (pushForm he e' φ A) i (φ x) =
      ∑ k, selfDualTurn (frameMatrix he e' x) i k • P.toFun A k x
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M) : IsConnection I q A →
    IsConnection I q a → P'.deriv (pushForm he e' φ A) (pushForm he e' φ a) i (φ x) =
      ∑ k, selfDualTurn (frameMatrix he e' x) i k • P.deriv A a k x

/-- **Perturbations are carried over** by an isometry. -/
theorem IsIsometry.exists_isPushedTerm (h : IsIsometry G he e' f φ) (ht : IsTwist e q)
    (ht' : IsTwist e' q) (he' : IsLocalFrameOn I E ∞ e' univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he e' x i j)
    (P : Perturbation (I := I) e q) :
    ∃ P' : Perturbation (I := I) f q, IsPushedTerm he e' φ P P' ∧ P'.support = φ '' P.support ∧
      (P.HasCompactDomain → P'.HasCompactDomain) := by
  have hO := fun x => (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1
  have h1 : ∀ x, frameMatrix he' e x = (frameMatrix he e' x).transpose := fun x => by
    rw [← mul_one (frameMatrix he' e x), ← (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (hO x),
      ← mul_assoc, frameMatrix_mul_symm he' he, one_mul]
  obtain ⟨P₁, h2, h3, h4, h5⟩ := P.exists_inFrame ht ht' he he'
    (S := fun x => selfDualTurn (frameMatrix he e' x)) hR (fun i j => by
      simp only [h1]
      exact hR j i) (fun i j => isBoundedFunction_valueTurn he hR i.succ j.succ)
    fun g x => by rw [ht.frameMatrix_smul ht' he]
  have h6 : ∀ A : Fin 4 → M → ℍ[ℝ], (fun k x => pushForm he e' φ A k (φ x)) = formIn he e' A :=
    fun A => funext fun k => funext fun x => pushForm_apply A k x
  refine ⟨P₁.push h.mfderiv_eq h.map_smul he' hf, ⟨fun {A} i x hA => ?_, fun {A a} i x hA ha => ?_⟩,
    congrArg (image φ) h2, fun hP => ?_⟩
  · show P₁.toFun (fun k x => pushForm he e' φ A k (φ x)) i (φ.symm (φ x)) = _
    rw [h6, φ.symm_apply_apply, h4 A hA]
  · show P₁.deriv (fun k x => pushForm he e' φ A k (φ x)) (fun k x => pushForm he e' φ a k (φ x)) i
      (φ.symm (φ x)) = _
    rw [h6, h6, φ.symm_apply_apply, h5 A a hA ha]
  · obtain ⟨L, hL, h7⟩ := h3 hP
    refine ⟨φ '' L, hL.image φ.continuous, fun u v huv => funext fun y => ?_⟩
    exact congrFun (h7 (u ∘ φ) (v ∘ φ) fun x hx => huv (mem_image_of_mem φ hx)) (φ.symm y)

end FurtherProofs.PropertyP
