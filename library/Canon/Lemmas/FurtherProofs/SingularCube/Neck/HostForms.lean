/-
The bundle of a slice which contains the place of a crossing, over the ball and the tongue.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Rays
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostMap

/-!
# The bundle of a host over the ball and the tongue

Over the ball of the changes of a crossing the bundle of a host is that of the functions and
one-forms.  This isomorphism is carried along the tongue, where the link does not meet it.

## Main result

* `FurtherProofs.SingularCube.IsHost.exists_isCovered_formAlgebra`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}

/-- **The bundle of a host is that of the functions and one-forms** near every compact convex part
of the ball and of its tongue. -/
theorem IsHost.exists_isCovered_formAlgebra {F : QuaternionBundle T}
    {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y} {ε m : ℝ}
    {Ψ : Circle × ℂ → Y} (h : IsHost F S C q ε m Ψ) (hε : 0 < ε)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsCompact W) (hWc : Convex ℝ W)
    (hWε : ∀ p ∈ W, |ε * p 0| < Real.pi ∧ |ε * p 2| < Real.pi) {a b : ℝ} (hab : a < b)
    (hWm : ∀ p ∈ W, a ≤ p 1 → ‖p‖ < m)
    (hWC : ∀ p ∈ W, p 1 ≤ b → Ψ (tonguePoint ε p) ∉ C.zeros) (hne : ∃ p ∈ W, b ≤ p 1) :
    ∃ (A : Set X) (hA : IsOpen A) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ p ∈ W, q.symm (Ψ (tonguePoint ε p)) ∈ A) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      T.formAlgebra.IsCovered F.toMetricBundle (OpenPartialHomeomorph.ofSet A hA) V ∧
      ∀ᶠ p in 𝓝ˢ (W ∩ {p | b ≤ p 1}), V (q.symm (Ψ (tonguePoint ε p))) = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨O, hO, hOm, hOF⟩ := h.exists_agreesAlong
  by_cases hWa : ∀ p ∈ W, a ≤ p 1
  · exact ⟨O, hO, fun _ => .refl ℝ ℍ[ℝ], fun p hp => hOm p (hWm p hp (hWa p hp)).le,
      fun _ _ _ => rfl, hOF.isCovered, .of_forall fun _ => rfl⟩
  push Not at hWa
  obtain ⟨y, hyW, hya⟩ := hWa
  obtain ⟨x, hxW, hxb⟩ := hne
  have : T2Space X := q.isEmbedding.t2Space
  have hβ := h.isLocalDiffeomorph_tongue hε.ne'
  let f (p : EuclideanSpace ℝ (Fin 3)) : X := q.symm (Ψ (tonguePoint ε p))
  have hf : Continuous f := q.symm.continuous.comp hβ.contMDiff.continuous
  have hfo : IsOpenMap f := q.symm.isOpenMap.comp hβ.isLocalHomeomorph.isOpenMap
  have hc (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  have hi : InjOn f {p | |ε * p 0| < Real.pi ∧ |ε * p 2| < Real.pi} := fun p hp p' hp' hpp =>
    smul_right_injective _ hε.ne' (injOn_tonguePoint_of_abs_lt hp hp' (by
      rw [tonguePoint_smul, tonguePoint_smul]
      exact h.injective (q.symm.injective hpp)))
  have hs (i : Fin 3) : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |ε * p i| < Real.pi} :=
    isOpen_lt (by fun_prop) continuous_const
  have hC : IsClosed C.zeros := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    obtain ⟨k, hk⟩ := C.exists_mem_source x
    have h1 := (C.isEquationSystem.isOpen k).mem_nhds hk
    filter_upwards [h1, ((C.isEquationSystem.contMDiffOn k).contMDiffAt
      h1).continuousAt.eventually_ne (mt (C.isEquationSystem.eq_zero_iff hk).1 hx)] with z hz hz'
      using mt (C.isEquationSystem.eq_zero_iff hz).2 hz'
  have hz := hC.isOpen_compl.preimage hβ.contMDiff.continuous
  -- a convex set round the given one
  obtain ⟨δ, hδ, hδW⟩ := hW.exists_cthickening_subset_open (((hs 0).inter (hs 2)).inter
    (((isOpen_lt (hc 1) continuous_const).union (hO.preimage hf)).inter
      ((isOpen_lt continuous_const (hc 1)).union hz))) fun p hp => ⟨hWε p hp,
        (lt_or_ge (p 1) a).imp_right fun h1 => hOm p (hWm p hp h1).le,
          (lt_or_ge b (p 1)).imp_right (hWC p hp)⟩
  have hWδ : W ⊆ thickening δ W := self_subset_thickening hδ W
  have hδδ : thickening δ W ⊆ cthickening δ W := thickening_subset_cthickening δ W
  -- its part outside of the ball
  obtain ⟨x₀, hx₀W, hx₀⟩ := hWc.isPreconnected.intermediate_value hyW hxW (hc 1).continuousOn
    (show (a + 3 * b) / 4 ∈ _ from ⟨by linarith, by linarith⟩)
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ W ∩ {p | p 1 < b}
  have hZ : IsOpen Z := isOpen_thickening.inter (isOpen_lt (hc 1) continuous_const)
  have hZc : Convex ℝ Z :=
    (hWc.thickening δ).inter (convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).isLinear b)
  have hx₀Z : x₀ ∈ Z := ⟨hWδ hx₀W, hx₀.trans_lt (by linarith)⟩
  have hb {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cthickening δ W) (hpb : p 1 ≤ b) :
      (|ε * p 0| < Real.pi ∧ |ε * p 2| < Real.pi) ∧ Ψ (tonguePoint ε p) ∉ C.zeros :=
    ⟨(hδW hp).1, (hδW hp).2.2.resolve_left hpb.not_gt⟩
  obtain ⟨g, hg, hgs, hgs', hgΨ⟩ := ConeStructure.exists_regularChart h.isLocalDiffeomorphAt
    (((hs 0).inter (hs 2)).inter hz) ⟨x₀, hb (hδδ hx₀Z.1) hx₀Z.2.le⟩ (fun p _ => hβ p)
    (fun p hp p' hp' hpp => hi hp.1 hp'.1 (congrArg q.symm hpp)) fun p hp => hp.2
  have hgZ : (g.restrOpen Z hZ).source = Z :=
    inter_eq_right.2 fun p hp => hg ▸ hb (hδδ hp.1) hp.2.le
  have hK : IsCompact (g '' (cthickening δ W ∩ {p | p 1 ≤ b})) :=
    (hW.cthickening.inter_right (isClosed_le (hc 1) continuous_const)).image_of_continuousOn
      (g.continuousOn.mono fun p hp => hg ▸ hb hp.1 hp.2)
  have hgK : (g.restrOpen Z hZ).target ⊆ g '' (cthickening δ W ∩ {p | p 1 ≤ b}) := fun y hy =>
    have h1 := ((g.restrOpen Z hZ).map_target hy).2
    ⟨_, ⟨hδδ h1.1, h1.2.out.le⟩, (g.restrOpen Z hZ).right_inv hy⟩
  have hZO {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening δ W) (hpa : a < p 1) : f p ∈ O :=
    (hδW (hδδ hp)).2.1.resolve_left hpa.not_gt
  have hgf {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Z) : (g p).1 = f p :=
    hgΨ p (hb (hδδ hp.1) hp.2.le)
  obtain ⟨V, hV, hVc, hV1⟩ := QuaternionBundle.exists_isCovered_of_starConvex
    (F := T.formAlgebra) (F' := F) (e := .refl X) (fun x _ => ⟨_, isLift_refl x⟩)
    (b := g.restrOpen Z hZ) (c := g.restrOpen Z hZ) (hgs.mono inter_subset_left)
    (hgs'.mono inter_subset_left) (hgs.mono inter_subset_left) (hgs'.mono inter_subset_left) rfl
    (fun p _ => ⟨mem_univ _, rfl⟩) (hgZ.symm ▸ hx₀Z) (hgZ.symm ▸ hZc.starConvex hx₀Z) hK hgK hK hgK
    (V := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) hO
    (.of_forall fun x hx => ⟨_, .rfl, .ofSet O hO, hx.2, .rfl, hOF.isCovered⟩)
    (l := -EuclideanSpace.proj 1) (r := -a) (r' := -((a + b) / 2))
    (by simp [hx₀]; linarith) (by linarith) fun p hp hpa =>
      hgf hp.2 ▸ hZO hp.2.1 (neg_lt_neg_iff.1 hpa)
  -- the two parts are pasted
  have hP : IsOpen (thickening δ W ∩ {p | (a + b) / 2 < p 1}) :=
    isOpen_thickening.inter (isOpen_lt continuous_const (hc 1))
  refine ⟨f '' thickening δ W, hfo _ isOpen_thickening, fun x =>
    if x ∈ f '' (thickening δ W ∩ {p | (a + b) / 2 < p 1}) then .refl ℝ ℍ[ℝ] else V x,
    fun p hp => ⟨p, hWδ hp, rfl⟩, fun x p q => ?_, .of_forall ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [rfl, hV x p q]
  · rintro _ ⟨p, hp, rfl⟩
    obtain hpb | hpb := lt_or_ge ((a + b) / 2) (p 1)
    · refine ⟨_, ?_, .ofSet O hO, hZO hp (by linarith), .rfl, hOF.isCovered⟩
      filter_upwards [(hfo _ hP).mem_nhds ⟨p, ⟨hp, hpb⟩, rfl⟩] with y hy using (if_pos hy).symm
    · have hpZ : p ∈ Z := ⟨hp, hpb.trans_lt (by linarith)⟩
      refine ⟨V, ?_, (OpenPartialHomeomorph.refl X).restrOpen _ (RegularPart.isOpenEmbedding_val
        |>.isOpenMap _ (g.restrOpen Z hZ).open_target), ⟨mem_univ _, _,
          (g.restrOpen Z hZ).map_source (hgZ.symm ▸ hpZ), hgf hpZ⟩, .rfl, hVc⟩
      filter_upwards [(hfo Z hZ).mem_nhds ⟨p, hpZ, rfl⟩] with y hy
      split_ifs with hyP
      · obtain ⟨p', hp', rfl⟩ := hy
        obtain ⟨p'', hp'', h1⟩ := hyP
        obtain rfl := hi (hδW (hδδ hp''.1)).1 (hδW (hδδ hp'.1)).1 h1
        exact hgf hp' ▸ hV1 p'' (hgZ.symm ▸ hp') (neg_lt_neg hp''.2)
      · rfl
  · filter_upwards [hP.mem_nhdsSet.2 fun p hp => ⟨hWδ hp.1, hp.2.out.trans_lt' (by linarith)⟩]
      with p hp using if_pos ⟨p, hp, rfl⟩

end FurtherProofs.SingularCube
