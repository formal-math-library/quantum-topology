/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Manifold.SupportedFamilyEquiv
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedMovePoints
import Canon.Lemmas.Skein.SLnCut.Transverse
import Canon.Lemmas.Skein.SLnCut.TurnExists
import Canon.Lemmas.Skein.SLnWeb.Ambient
import Canon.Lemmas.Tangle.SkeletonLink

/-!
# Crossings moved along a wall

In a wall chart finitely many points of the thickened wall are moved to any others by a
diffeotopy which keeps the distance from the wall.  It carries a web to an isotopic one, which
crosses the wall with the same speeds.

## Main definitions

* `FurtherTheorems.SLnInjective.IsAcross`: a direction across a wall.

## Main results

* `FurtherTheorems.SLnInjective.exists_isPush_wall`: the diffeotopy.
* `FurtherTheorems.SLnInjective.exists_isotopic_push`: the isotopy of webs of a diffeotopy.
* `FurtherTheorems.SLnInjective.IsAcross.fibreCoord_ne_zero`: directions across a wall in a wall chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Points moved along a wall.**  In a wall chart finitely many points of the thickened wall are
moved to any others by a diffeotopy that keeps the distance from the wall. -/
theorem exists_isPush_wall [T2Space S] (hψ : IsWallChart o A ch ψ) {ι : Type*} [Finite ι]
    {r r' : ι → EuclideanSpace ℝ (Fin 3)} (hr : Injective r) (hr' : Injective r')
    (h0 : ∀ i, r i 0 = 0) (h0' : ∀ i, r' i 0 = 0) :
    ∃ (Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Manifold.IsPush (thickenedOrientation o) (range ψ) Φ ∧ ContDiff ℝ ∞ g ∧
        (∀ q, Φ (ψ q) = ψ (g q)) ∧ (∀ q, g q 0 = q 0) ∧ (∀ i, g (r i) = r' i) ∧
        ∀ x, (Φ x).1 ∈ A ↔ x.1 ∈ A := by
  have hF := hψ.isFibreChart
  -- the motion of the plane of the wall
  have hinj : ∀ {r : ι → EuclideanSpace ℝ (Fin 3)}, Injective r → (∀ i, r i 0 = 0) →
      Injective fun i => (r i 1, r i 2) := by
    intro r hr h0 i j hij
    refine hr ?_
    ext k
    fin_cases k
    · exact (h0 i).trans (h0 j).symm
    · exact congrArg Prod.fst hij
    · exact congrArg Prod.snd hij
  obtain ⟨Θ, hΘ, hΘr⟩ := Manifold.exists_isSupportedFamily_forall_apply_eq (E := ℝ × ℝ) (by simp)
    isOpen_univ isPreconnected_univ (hinj hr h0) (hinj hr' h0') (fun _ => mem_univ _)
    fun _ => mem_univ _
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 := (hΘ.fibre_snd (V := univ) β.contDiff (isCompact_closedBall (0 : ℝ) 2) (subset_univ _)
    fun a ha => β.zero_of_le_dist (not_le.1 ha).le).comp_equiv TangleB.tripleOfEuclid
  set Ξ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun t x =>
    TangleB.tripleOfEuclid.symm ((TangleB.tripleOfEuclid x).1,
      Θ (t * β (TangleB.tripleOfEuclid x).1) (TangleB.tripleOfEuclid x).2)
  obtain ⟨Φ, hΦ, hΦψ⟩ := (h1.mono (subset_univ _)).exists_isPush (q := ψ) _ isOpen_univ
    hF.contMDiff.contMDiffOn (fun z _ => hF.preserves z) hF.injective.injOn
  have hwall : ∀ q, (ψ q).1 ∈ A ↔ q 0 = 0 := fun q => by
    rw [hψ.mem_wall_iff _ (hF.proj_mem_source q), hF.chart_proj]
    rfl
  refine ⟨Φ, Ξ 1, image_univ ▸ hΦ, h1.contDiff 1, fun q => hΦψ q (mem_univ q), fun q => rfl,
    fun i => ?_, fun x => ?_⟩
  swap
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [hΦψ q (mem_univ q), hwall, hwall]
      rfl
    · rw [hΦ.eq_of_notMem (by rwa [image_univ])]
  have hβ : β (r i 0) = 1 := β.one_of_mem_closedBall (by rw [h0 i]; simp [β])
  have h2 : Ξ 1 (r i) = TangleB.tripleOfEuclid.symm (r i 0, Θ (1 * β (r i 0)) (r i 1, r i 2)) := rfl
  rw [h2, hβ, mul_one, hΘr i, h0 i, ← h0' i]
  exact TangleB.tripleOfEuclid.symm_apply_apply (r' i)

/-- The isotopy of a web by a diffeotopy off the boundary. -/
theorem exists_isotopic_push [T2Space S] {U : Set (S × ℝ)}
    (hU : ∀ x ∈ U, x.1 ∉ (𝓡∂ 2).boundary S)
    {Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΦ : Manifold.IsPush (thickenedOrientation o) U Φ) (W : FramedWeb (𝓡∂ 2) S n) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (L : Set (S × ℝ)), W.Isotopic W' ∧
      W'.frames = tangentPairMap Φ '' W.frames ∧ W'.vertices = Φ '' W.vertices ∧ IsClosed L ∧
      L ⊆ U ∧ FramedWeb.AgreeOutside L W W' := by
  obtain ⟨φ, hφ, -, -, hφ0, hφ1, L, hL, hLU, hφL⟩ := hΦ
  have hfix : ∀ t, ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → φ t x = x := fun t x hx =>
    hφL t x fun hxL => hU x (hLU hxL) hx
  obtain ⟨W', hW, hWf, hWv, hWs⟩ := W.exists_isotopic_image hφ hφ0 fun t =>
    respectsWalls_of_fix ((φ t).mdifferentiable (by simp)) (hfix t)
  have e1 : (φ 1 : S × ℝ → S × ℝ) = Φ := funext hφ1
  rw [e1] at hWf hWv hWs
  have hid : ∀ x ∉ L, Φ x = x := fun x hx => (hφ1 x).symm.trans (hφL 1 x hx)
  have himage : Φ '' L = L := by
    refine Subset.antisymm ?_ fun y hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_contra h
      have h1 : Φ x = x := Φ.injective (hid _ h)
      exact h (h1.symm ▸ hx)
    · by_contra h
      exact h (by rwa [← hid _ h, Φ.apply_symm_apply])
  refine ⟨W', L, hW, hWf, hWv, hL.isClosed, hLU, ?_, ?_, fun k => ?_⟩
  · have h : EqOn (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ) id
        (W.frames \ pairsOver L) := fun x hx => by
      have he : (Φ : S × ℝ → S × ℝ) =ᶠ[𝓝 x.1] id := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx.2] with y hy using hid y hy
      have hd : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ x.1 =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) id x.1 := he.mfderiv_eq
      rw [mfderiv_id] at hd
      exact tangentPair_ext he.eq_of_nhds (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ]
        EuclideanSpace ℝ (Fin 2) × ℝ => L x.2.1) hd) (congrArg (fun L :
        EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L x.2.2) hd)
    conv_rhs => rw [hWf, ← himage, (tangentPairMap_image_inter_pairsOver Φ _ _).2, h.image_eq,
      image_id]
  · have h : EqOn Φ id (W.vertices \ L) := fun x hx => hid x hx.2
    conv_rhs => rw [hWv, ← himage, ← image_sdiff (f := ⇑Φ) Φ.injective, h.image_eq, image_id]
  · have h : EqOn Φ id (W.states k) := fun x hx => by
      rw [← e1]
      exact hfix 1 x (W.states_subset hx).2
    rw [hWs, h.image_eq, image_id]

/-! ### Directions across a wall -/

/-- The direction of the oriented framed point `x` is *across* the wall `A`: some function that
vanishes over the wall has a nonzero derivative in this direction. -/
def IsAcross (A : Set S) (x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  ∃ φ : S × ℝ → ℝ, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) φ x.1 ∧
    (∀ᶠ z in 𝓝 x.1, z.1 ∈ A → φ z = 0) ∧
    (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) φ x.1 x.2.1) ≠ 0

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Diffeomorphisms that keep the wall keep the directions across it. -/
theorem IsAcross.image {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsAcross A x)
    (Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΦ : ∀ x, (Φ x).1 ∈ A ↔ x.1 ∈ A) : IsAcross A (tangentPairMap Φ x) := by
  obtain ⟨φ, hφ, h0, hd⟩ := h
  have hs : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ.symm :=
    Φ.symm.mdifferentiable (by simp)
  have hφ' : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) φ (Φ.symm (Φ x.1)) := by
    rwa [Φ.symm_apply_apply]
  refine ⟨φ ∘ Φ.symm, hφ'.comp _ (hs _), ?_, ?_⟩
  · have h1 : Tendsto Φ.symm (𝓝 (Φ x.1)) (𝓝 x.1) := by
      have := Φ.symm.continuous.tendsto (Φ x.1)
      rwa [Φ.symm_apply_apply] at this
    filter_upwards [h1.eventually h0] with z hz hzA
    exact hz ((hΦ _).1 (by rwa [Φ.apply_symm_apply]))
  · have h1 := mfderiv_comp x.1 (hφ'.comp _ (hs (Φ x.1))) (Φ.mdifferentiable (by simp) x.1)
    rw [show (φ ∘ Φ.symm) ∘ Φ = φ from funext fun z => congrArg φ (Φ.symm_apply_apply z)] at h1
    intro hz
    refine hd ?_
    rw [h1]
    exact hz

/-- **In a wall chart directions across the wall have a nonzero first coordinate.** -/
theorem IsAcross.fibreCoord_ne_zero {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsAcross A x) (hψ : IsWallChart o A ch ψ) {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q = x.1)
    (hA : q 0 = 0) : fibreCoord ψ x.1 x.2.1 0 ≠ 0 := by
  obtain ⟨φ, hφ, h0, hd⟩ := h
  obtain ⟨p, v, f⟩ := x
  obtain rfl : ψ q = p := hq
  have hF := hψ.isFibreChart
  set w : EuclideanSpace ℝ (Fin 3) := fibreCoord ψ (ψ q) v
  intro hw
  have hg : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (φ ∘ ψ) q _ :=
    hφ.hasMFDerivAt.comp q (hF.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (hasMFDerivAt_iff_hasFDerivAt.1 hg).hasLineDerivAt w
  refine hd (Eq.trans ?_ (h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)))
  · exact (congrArg (fun u => mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) φ (ψ q) u)
      (mfderiv_fibreCoord hF q v)).symm
  · have hc : Tendsto (fun u : ℝ => ψ (q + u • w)) (𝓝 0) (𝓝 (ψ q)) := by
      have : Continuous fun u : ℝ => ψ (q + u • w) := hF.contMDiff.continuous.comp (by fun_prop)
      simpa using this.tendsto 0
    filter_upwards [hc.eventually h0] with u hu
    refine hu ?_
    rw [hψ.mem_wall_iff _ (hF.proj_mem_source _), hF.chart_proj]
    show (q + u • w) 0 = 0
    simp [hA, hw]

/-- The directions of a transverse web over the wall are across it. -/
theorem isAcross_of_isTransverse {W : FramedWeb (𝓡∂ 2) S n} (hW : W.IsTransverse A)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ W.frames) (hA : x.1.1 ∈ A) :
    IsAcross A x := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -, -, hT⟩ := hW
  rw [hf] at hx
  obtain ⟨U, hU, φ, hφ, hAU, hd, -⟩ := hT.exists_of_mem_frames hp hx hA
  have hφ' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ x.1.1 :=
    (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
  refine ⟨φ ∘ Prod.fst, hφ'.comp x.1 mdifferentiableAt_fst, ?_, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with z hz hzA
    exact (hAU.subset ⟨hzA, hz⟩).2
  · rw [mfderiv_comp x.1 hφ' mdifferentiableAt_fst, mfderiv_fst]
    exact hd

end FurtherTheorems.SLnInjective
