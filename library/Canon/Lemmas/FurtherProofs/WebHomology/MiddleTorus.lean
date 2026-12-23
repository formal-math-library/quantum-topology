/-
Marked bundles near the torus between two great circles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.At
import Canon.Lemmas.FurtherProofs.WebHomology.GreatBall
import Canon.Lemmas.FurtherProofs.WebHomology.HopfMap
import Canon.Lemmas.FurtherProofs.WebHomology.Marked
import Canon.Lemmas.FurtherProofs.WebHomology.TorusHeight

/-!
# Marked bundles near the middle torus

The middle torus lies between two great circles of the three-sphere.  Near this torus a bundle which
is marked on a ball with the great circles is the bundle of the Hopf link, after an isomorphism.

## Main results

* `FurtherProofs.WebHomology.IsGreatBall.hopfLink_subset`: the circles lie in the open ball.
* `FurtherProofs.WebHomology.IsMarked.exists_agreesAt`: marked bundles near the torus.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (ThreeSphere)

variable {K V : Set ThreeSphere} {φ : OpenPartialHomeomorph ThreeSphere Space}

/-- The two great circles lie in the open ball. -/
theorem IsGreatBall.hopfLink_subset (h : IsGreatBall K φ) : hopfLink ⊆ unitPart φ := by
  rw [← h.image_hopfLink]
  rintro _ ⟨u, hu, rfl⟩
  have h1 : u ∈ ball (0 : Space) 1 :=
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hu).trans (by norm_num))
  have h2 := h.closedBall_subset (ball_subset_closedBall h1)
  exact ⟨φ.map_target h2, by rwa [mem_preimage, φ.right_inv h2]⟩

/-- Near the middle torus there are no points of the great circles. -/
theorem sphereMap_ne_zero {x : ThreeSphere} (hx : |torusHeight x| < 1) :
    (sphereMap x).1 ≠ 0 ∧ (sphereMap x).2 ≠ 0 := by
  have h1 : ‖(sphereMap x).1‖ ^ 2 + ‖(sphereMap x).2‖ ^ 2 = 1 :=
    SeibergWitten.TorsionSide.Unknot.norm_sq_add_norm_sq x
  have h2 := abs_lt.1 hx
  rw [torusHeight] at h2
  constructor <;> intro h3 <;> rw [h3, norm_zero] at h1 h2 <;> linarith [h2.1, h2.2]

variable {A : Type} [TopologicalSpace A] [ChartedSpace Space A] [IsManifold (𝓡 3) ∞ A]
  [OrbifoldSpace (𝓡 3) A] {a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere} {δ : ℝ} {T : MetricFrame (𝓡 3) A 3}
  {F : QuaternionBundle T}

/-- On the ball a marked bundle is that of two functions, which are the given ones near the middle
torus. -/
private theorem IsMarked.exists_isHopfBy_eq
    (hF : IsMarked F (a.toHomeomorph.toOpenPartialHomeomorph.trans φ)) (hφ : IsGreatBall K φ)
    (hψ : IsHopfMap (𝓡 3) sphereMap) (hV : V ⊆ K)
    (h : IsBifold (a ⁻¹' (K ∪ hopfLink)) (a ⁻¹' V)) (hδ : δ < 1) :
    ∃ (ψ : A → ℂ × ℂ) (U : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsHopfMap (𝓡 3) ψ ∧
      IsHopfSpace (𝓡 3) (fun x : unitPart (a.toHomeomorph.toOpenPartialHomeomorph.trans φ) => ψ x) ∧
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (F.onPart (unitPart (a.toHomeomorph.toOpenPartialHomeomorph.trans φ))).IsHopfBy
        (fun x => ψ x) (fun x => U x) ∧
      (∀ x, |torusHeight (a x)| ≤ δ → ψ x = sphereMap (a x)) ∧
      ∀ x, ((ψ x).1 = 0 ↔ (sphereMap (a x)).1 = 0) ∧ ((ψ x).2 = 0 ↔ (sphereMap (a x)).2 = 0) := by
  have : T2Space A := a.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace A := a.toHomeomorph.symm.compactSpace
  set φ' := a.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have hP {x : A} (hx : x ∈ unitPart φ') : a x ∈ unitPart φ := ⟨hx.1.2, hx.2⟩
  have hl (x : ThreeSphere) : x ∈ hopfLink ↔ (sphereMap x).1 = 0 ∨ (sphereMap x).2 = 0 :=
    TightWeb.mem_hopfLink_iff
  have hK {x} (hx : x ∈ unitPart φ) : x ∉ K := hφ.disjoint.notMem_of_mem_left
    ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h.exists_isHopfSpace (P := unitPart φ')
    (C := {x | |torusHeight (a x)| ≤ δ}) (hψ.comp a.isLocalDiffeomorph) (fun x hx => by
      have h1 := hφ.hopfLink_subset ((hl _).2 hx)
      exact ⟨⟨mem_univ x, h1.1⟩, h1.2⟩)
    (fun x hx => (or_iff_right (hK (hP hx))).trans (hl _)) (fun x hx h1 => hK (hP hx) (hV h1))
    (isClosed_le (continuous_torusHeight.comp a.continuous).abs continuous_const)
    fun x hx => sphereMap_ne_zero (hx.trans_lt hδ)
  obtain ⟨ψ₀, hψ₀, hn, U₀, hU₀⟩ := hF
  obtain ⟨U, hU⟩ := exists_isHopfBy_unitPart (φ := φ')
    (fun u hu => ⟨hφ.closedBall_subset hu, mem_univ _⟩) hU₀ hψ₀
    (h1.comp (Manifold.isLocalDiffeomorph_subtype_val (unitPart φ'))) h2
    (fun x => ⟨eq_zero_iff (hn.1 x), eq_zero_iff (hn.2 x)⟩) fun x =>
      ⟨(h4 x).1.trans (hφ.fst_eq_zero_iff (hP x.2)).symm,
        (h4 x).2.trans (hφ.snd_eq_zero_iff (hP x.2)).symm⟩
  classical
  refine ⟨ψ, fun x => if hx : x ∈ unitPart φ' then U ⟨x, hx⟩ else .refl ℝ ℍ[ℝ], h1, h2,
    fun x p q => ?_, ?_, h3, h4⟩
  · dsimp only
    split_ifs with hx
    exacts [hU.map_mul _ p q, rfl]
  · have h5 : U = fun x : unitPart φ' => if hx : x.1 ∈ unitPart φ' then U ⟨x, hx⟩ else .refl ℝ _ :=
      funext fun x => by rw [dif_pos x.2]
    rwa [← h5]

/-- **Marked bundles near the middle torus.**  The bundle `F` over a copy `A` of the three-sphere is
isomorphic to a bundle `F₁` which is equal to that of the Hopf link near the torus.  On the ball
`F₁` is the bundle of two functions `ψ`. -/
theorem IsMarked.exists_agreesAt [OrbifoldSpace (𝓡 3) ThreeSphere]
    {T₀ : MetricFrame (𝓡 3) ThreeSphere 3} {F₀ : QuaternionBundle T₀}
    {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    {o : Manifold.Orientation (𝓡 3) A} (ha : o.Preserves (Manifold.sphereOrientation 3) a)
    (hV : V ⊆ K) (h : IsBifold (a ⁻¹' (K ∪ hopfLink)) (a ⁻¹' V)) (hφ : IsGreatBall K φ)
    (hφδ : ∀ x, |torusHeight x| ≤ δ → x ∈ unitPart φ) (hδ : δ < 1) (hT : T.IsOver o)
    (hF : IsMarked F (a.toHomeomorph.toOpenPartialHomeomorph.trans φ)) :
    ∃ (F₁ : QuaternionBundle T) (R : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (ψ : A → ℂ × ℂ)
      (U : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ x p q, R x (p * q) = R x p * R x q) ∧
      F₁.IsCovered F.toMetricBundle (.refl A) R ∧
      (∀ x, |torusHeight x| < δ → F₀.AgreesAt F₁.toMetricBundle a.symm x) ∧
      IsHopfMap (𝓡 3) ψ ∧ (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (∀ x, a x ∈ unitPart φ → F₁.IsHopfAt ψ U x) ∧
      (∀ x, |torusHeight (a x)| < δ → ψ x = sphereMap (a x) ∧ U x = U₀ (a x)) ∧
      ∀ x, ((ψ x).1 = 0 ↔ (sphereMap (a x)).1 = 0) ∧ ((ψ x).2 = 0 ↔ (sphereMap (a x)).2 = 0) := by
  obtain ⟨hS, -⟩ := h₀
  obtain ⟨ψ, U, hψ, hψP, hUm, hU, hψC, hψ0⟩ := hF.exists_isHopfBy_eq hφ hS.isHopfMap hV h hδ
  set φ' := a.toHomeomorph.toOpenPartialHomeomorph.trans φ
  let S : Set ThreeSphere := {x | |torusHeight x| < δ}
  have hSo : IsOpen S := isOpen_lt continuous_torusHeight.abs continuous_const
  let c := a.symm.toHomeomorph.toOpenPartialHomeomorph.restrOpen S hSo
  have hc {x} (hx : x ∈ c.source) : a.symm x ∈ unitPart φ' := by
    have h1 := hφδ x hx.2.le
    rw [← a.apply_symm_apply x] at h1
    exact ⟨⟨mem_univ _, h1.1⟩, h1.2⟩
  let m (x : ThreeSphere) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U₀ x).symm.trans (U (a.symm x))
  have hm : F₀.IsCovered F.toMetricBundle c m := by
    refine .of_forall fun x hx => ?_
    let i := (unitPart φ').openPartialHomeomorphSubtypeCoe ⟨_, hc hx⟩
    have hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i.symm i.target :=
      Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ =>
        Manifold.isLocalDiffeomorph_subtype_val _ x
    have hi' {y} (hy : y ∈ c.source) : a.symm y ∈ i.target :=
      (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _).ge (hc hy)
    have h1 := QuaternionBundle.IsHopfBy.isCovered
      (hψ.comp (Manifold.isLocalDiffeomorph_subtype_val (unitPart φ'))) hψP hS.isHopfSpace
      hS.toIsHopfBy hU (j := c.trans i.symm) (hi.comp' a.symm.contMDiff.contMDiffOn)
      (a.contMDiff.contMDiffOn.comp' contMDiff_subtype_val.contMDiffOn) fun y hy => by
        show ψ (i (i.symm (a.symm y))) = _
        rw [i.right_inv (hi' hy.1), hψC _ (by rw [a.apply_symm_apply]; exact hy.1.2.le),
          a.apply_symm_apply]
    refine ⟨_, ?_, (c.trans i.symm).trans i, ⟨⟨hx, hi' hx⟩, mem_univ _⟩, ?_,
      h1.trans (F.isIdentification_onPart (j := i) fun _ _ => rfl).isCovered⟩
    · filter_upwards [c.open_source.mem_nhds hx] with y hy
      show (U₀ y).symm.trans (U (i (i.symm (a.symm y)))) = _
      rw [i.right_inv (hi' hy)]
    · filter_upwards [c.open_source.mem_nhds hx] with y hy using i.right_inv (hi' hy)
  have hp : T₀.IsPositive T c := hS.isOver.isPositive_of_isLift hT
    (fun y _ => hS.isHopfSpace.contMDiff_proj.mdifferentiableAt (by simp))
    (fun y hy => (h.isLocalDiffeomorphAt ((h.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp))
    (fun y _ _ => ⟨a.symm.mdifferentiable (by simp) _, ha.diffeomorph_symm _⟩)
    fun x hx => (hm x hx).imp fun e ⟨_, he⟩ => he.toIsLift
  have hs {R : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ p q, R (p * q) = R p * R q) (p q) :
      R.symm (p * q) = R.symm p * R.symm q := R.injective (by simp [hR])
  obtain ⟨F₁, R, hR, hF₁, h1⟩ := F.exists_withFibres (η := Unit) (fun _ => F₀) (c := fun _ => c)
    (m := fun _ => m) (fun _ => hp) (fun _ x p q => by simp [m, hs (hS.map_mul x), hUm])
    (fun _ => hm) fun x y hxy => (hxy rfl).elim
  obtain ⟨h1, h2⟩ := h1 ()
  refine ⟨F₁, R, ψ, fun x => (U x).trans (R x).symm, hR, hF₁,
    fun x hx => h1.agreesAt (x := x) ⟨mem_univ x, hx⟩, hψ, fun x p q => by simp [hs (hR x), hUm],
    fun x hx => ?_, fun x hx => ⟨hψC x hx.le, ?_⟩, hψ0⟩
  · have h3 := QuaternionBundle.isHopfAt_onPart_iff.1
      (hU.isHopfAt ⟨x, ⟨mem_univ x, hx.1⟩, hx.2⟩)
    exact h3.of_isCoveredAt (f := id) ⟨.refl A, mem_univ x, .rfl,
      (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive, hF₁⟩ (.of_forall fun _ => rfl)
      (.of_forall fun _ => rfl)
  · have h3 := h2 (lift (a x)) (hS.isHopfSpace.mem_regular_iff.2 (by
      rw [proj_lift]
      exact sphereMap_ne_zero (hx.trans hδ))) (by
        rw [proj_lift]
        exact ⟨mem_univ _, hx⟩)
    have h4 : R x = (U₀ (a x)).symm.trans (U x) := by
      have h5 : c (a x) = x := a.symm_apply_apply x
      simpa only [proj_lift, h5, m, a.symm_apply_apply] using h3
    refine LinearIsometryEquiv.ext fun p => (R x).injective ?_
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, h4]
    simp

end FurtherProofs.WebHomology
